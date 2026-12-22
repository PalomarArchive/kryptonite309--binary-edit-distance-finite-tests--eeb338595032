module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part41 : k.Span 5248 5376 :=
  piece 5248 16 ⋈
  piece 5264 16 ⋈
  piece 5280 16 ⋈
  piece 5296 16 ⋈
  piece 5312 16 ⋈
  piece 5328 16 ⋈
  piece 5344 16 ⋈
  piece 5360 16
#print axioms part41
end Grid91.K4
