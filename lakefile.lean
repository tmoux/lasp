import Lake
open Lake DSL

package «lasp» where
  moreLeanArgs := #[]

target lasp_simd.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "lasp_simd.o"
  let srcJob ← inputTextFile <| pkg.dir / "cbits" / "lasp_simd.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-O3", "-fPIC"] "cc" getLeanTrace

extern_lib libleanlasp_simd pkg := do
  let ffiO ← lasp_simd.o.fetch
  let name := nameToStaticLib "lasp_simd"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

@[default_target]
lean_lib «Lasp» where
  -- Core library, proofs, and staged metaprogramming codegen.
  -- Precompiling modules links `libleanlasp_simd` into shared libraries so
  -- `lake env lean --run` scripts can execute `@[extern]` SIMD primitives
  -- and `compile_parser` runs at native compiled speed.
  precompileModules := true

lean_lib «LaspBenchLib» where
  srcDir := "bench"

lean_exe «lasp-test» where
  root := `LaspTest
  srcDir := "test"

lean_exe «lasp-bench» where
  root := `Main
  srcDir := "bench"
