import Lake
open Lake DSL

package «lasp» where
  moreLeanArgs := #[]

@[default_target]
lean_lib «Lasp» where
  -- Core library, proofs, and staged metaprogramming codegen

lean_lib «LaspBenchLib» where
  srcDir := "bench"

lean_exe «lasp-test» where
  root := `LaspTest
  srcDir := "test"

lean_exe «lasp-bench» where
  root := `Main
  srcDir := "bench"
