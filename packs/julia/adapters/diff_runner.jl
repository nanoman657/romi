#!/usr/bin/env julia
# Zero-dependency JSON-lines differential-test runner for ROMI Julia targets.
# Usage: julia adapters/diff_runner.jl --target path/to/file.jl::fn_name

function _skip_ws(s::AbstractString, i::Int)
    while i <= lastindex(s) && s[i] in (' ', '\t', '\r', '\n')
        i = nextind(s, i)
    end
    return i
end

function _parse_json_val(s::AbstractString, i::Int)
    i = _skip_ws(s, i)
    c = s[i]
    if c == '{'
        d = Dict{String, Any}()
        i = _skip_ws(s, nextind(s, i))
        if s[i] == '}'
            return d, nextind(s, i)
        end
        while true
            k, i = _parse_json_val(s, i)
            i = _skip_ws(s, i)
            @assert s[i] == ':'
            v, i = _parse_json_val(s, nextind(s, i))
            d[String(k)] = v
            i = _skip_ws(s, i)
            if s[i] == '}'
                return d, nextind(s, i)
            end
            @assert s[i] == ','
            i = nextind(s, i)
        end
    elseif c == '['
        arr = Any[]
        i = _skip_ws(s, nextind(s, i))
        if s[i] == ']'
            return arr, nextind(s, i)
        end
        while true
            v, i = _parse_json_val(s, i)
            push!(arr, v)
            i = _skip_ws(s, i)
            if s[i] == ']'
                return arr, nextind(s, i)
            end
            @assert s[i] == ','
            i = nextind(s, i)
        end
    elseif c == '"'
        buf = IOBuffer()
        i = nextind(s, i)
        while s[i] != '"'
            if s[i] == '\\'
                i = nextind(s, i)
                esc = s[i]
                if esc == 'n'; write(buf, '\n')
                elseif esc == 'r'; write(buf, '\r')
                elseif esc == 't'; write(buf, '\t')
                elseif esc == '"'; write(buf, '"')
                elseif esc == '\\'; write(buf, '\\')
                else write(buf, esc)
                end
            else
                write(buf, s[i])
            end
            i = nextind(s, i)
        end
        return String(take!(buf)), nextind(s, i)
    elseif startswith(SubString(s, i), "true")
        return true, i + 4
    elseif startswith(SubString(s, i), "false")
        return false, i + 5
    elseif startswith(SubString(s, i), "null")
        return nothing, i + 4
    else
        j = i
        while j <= lastindex(s) && (isdigit(s[j]) || s[j] in ('-', '+', '.', 'e', 'E'))
            j = nextind(s, j)
        end
        tok = SubString(s, i, prevind(s, j))
        val = ('.' in tok || 'e' in tok || 'E' in tok) ? parse(Float64, tok) : parse(Int64, tok)
        return val, j
    end
end

function _to_json(v)
    if v === nothing
        return "null"
    elseif v isa Bool
        return v ? "true" : "false"
    elseif v isa Integer
        return string(v)
    elseif v isa AbstractFloat
        return isfinite(v) ? string(v) : "\"$(v)\""
    elseif v isa AbstractString
        esc = replace(v, "\\" => "\\\\", "\"" => "\\\"", "\n" => "\\n", "\r" => "\\r", "\t" => "\\t")
        return "\"" * esc * "\""
    elseif v isa AbstractVector || v isa Tuple
        return "[" * join([_to_json(x) for x in v], ",") * "]"
    elseif v isa AbstractDict
        pairs = [_to_json(string(k)) * ":" * _to_json(val) for (k, val) in v]
        return "{" * join(pairs, ",") * "}"
    else
        return _to_json(string(v))
    end
end

function _main()
    idx = findfirst(==("--target"), ARGS)
    if idx === nothing || idx == length(ARGS)
        println(stderr, "error: --target <file.jl>::<fn> required")
        exit(1)
    end
    target = ARGS[idx + 1]
    parts = split(target, "::"; limit=2)
    file_path, fn_name = String(parts[1]), String(parts[2])
    mod = Module(:RomiTarget)
    Base.include(mod, abspath(file_path))
    fn = getfield(mod, Symbol(fn_name))

    for raw in eachline(stdin)
        line = strip(raw)
        isempty(line) && continue
        try
            req, _ = _parse_json_val(line, 1)
            args = get(req, "args", Any[])
            res = fn(args...)
            println(_to_json(Dict("ok" => res)))
        catch e
            cls = string(nameof(typeof(e)))
            msg = sprint(showerror, e)
            println(_to_json(Dict("exc" => cls, "msg" => msg)))
        end
        flush(stdout)
    end
end

_main()
