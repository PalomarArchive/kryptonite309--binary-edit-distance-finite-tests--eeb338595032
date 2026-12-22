module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part4 : k.Span 512 640 :=
  piece 512 16 ⋈
  piece 528 16 ⋈
  piece 544 16 ⋈
  piece 560 16 ⋈
  piece 576 16 ⋈
  piece 592 16 ⋈
  piece 608 16 ⋈
  piece 624 16
#print axioms part4
end Grid91.K4
