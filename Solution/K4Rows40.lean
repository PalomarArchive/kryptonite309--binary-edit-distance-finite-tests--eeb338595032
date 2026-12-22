module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part40 : k.Span 5120 5248 :=
  piece 5120 16 ⋈
  piece 5136 16 ⋈
  piece 5152 16 ⋈
  piece 5168 16 ⋈
  piece 5184 16 ⋈
  piece 5200 16 ⋈
  piece 5216 16 ⋈
  piece 5232 16
#print axioms part40
end Grid91.K4
