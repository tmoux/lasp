import Lasp
import LaspBenchLib.Grammars

/-!
# LaspBenchLib.Compiled

Compile-time staged compilation of all 11 benchmark parsers via `compile_parser`.
-/

namespace LaspBench

compile_parser parseDyck  (dyckLexer,  dyckGrammar)
compile_parser parseSexp  (sexpLexer,  sexpGrammar)
compile_parser parseJson  (jsonLexer,  jsonGrammar)
compile_parser parsePpm   (ppmLexer,   ppmGrammar)
compile_parser parseCsv   (csvLexer,   csvGrammar)
compile_parser parseArith (arithLexer, arithGrammar)
compile_parser parsePgn   (pgnLexer,   pgnGrammar)
compile_parser parseHttp  (httpLexer,  httpGrammar)
compile_parser parseToml    (tomlLexer,    tomlGrammar)
compile_parser parseProm    (promLexer,    promGrammar)
compile_parser parseBiscuit (biscuitLexer, biscuitGrammar)

end LaspBench
