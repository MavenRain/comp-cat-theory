import Lake
open Lake DSL

package «comp-cat-theory» where
  version := v!"0.1.0"

meta if get_config? env = some "dev" then
require «doc-gen4» from git
  "https://github.com/leanprover/doc-gen4" @ "498457dedc5b"

@[default_target]
lean_lib «CompCatTheory» where
  roots := #[`CompCatTheory]
  moreLeanArgs := #["-DwarningAsError=true"]
