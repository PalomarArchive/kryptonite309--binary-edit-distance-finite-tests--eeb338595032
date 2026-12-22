module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part32 : k.Span 4096 4224 :=
  piece 4096 16 ⋈
  piece 4112 16 ⋈
  piece 4128 16 ⋈
  piece 4144 16 ⋈
  piece 4160 16 ⋈
  piece 4176 16 ⋈
  piece 4192 16 ⋈
  piece 4208 16
#print axioms part32
end Grid91.K4
