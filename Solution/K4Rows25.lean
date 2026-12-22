module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part25 : k.Span 3200 3328 :=
  piece 3200 16 ⋈
  piece 3216 16 ⋈
  piece 3232 16 ⋈
  piece 3248 16 ⋈
  piece 3264 16 ⋈
  piece 3280 16 ⋈
  piece 3296 16 ⋈
  piece 3312 16
#print axioms part25
end Grid91.K4
