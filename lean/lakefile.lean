import Lake

open Lake DSL

package NT where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "5e932f97dd25535344f80f9dd8da3aab83df0fe6"

-- Retain the original module names of the 5,228-file numerical certificate.
require witness from "Certificates/ParameterUniversality"

@[default_target]
lean_lib NT where
  moreLeanArgs := #["--tstack=65536"]
  globs := #[.one `NT]
