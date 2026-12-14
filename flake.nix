{
  description = "lasp - Formally verified typed algebraic parser combinators with staged lexer-parser fusion in Lean 4";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs =
    { self, nixpkgs }:
    let
      supportedSystems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs supportedSystems;
    in
    {
      devShells = forAllSystems (
        system:
        let
          pkgs = import nixpkgs { inherit system; };
        in
        {
          default = pkgs.mkShell {
            packages = with pkgs; [
              lean4
              clang
              gcc
              gnumake
            ];
            shellHook = ''
              echo "lasp dev shell ready ($(lean --version | head -n1))"
            '';
          };
        }
      );
    };
}
