module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part3 : k.Span 384 512 :=
  piece 384 16 ⋈
  piece 400 16 ⋈
  piece 416 16 ⋈
  piece 432 16 ⋈
  piece 448 16 ⋈
  piece 464 16 ⋈
  piece 480 16 ⋈
  piece 496 16
#print axioms part3
end Grid91.K4
