module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part36 : k.Span 4608 4736 :=
  piece 4608 16 ⋈
  piece 4624 16 ⋈
  piece 4640 16 ⋈
  piece 4656 16 ⋈
  piece 4672 16 ⋈
  piece 4688 16 ⋈
  piece 4704 16 ⋈
  piece 4720 16
#print axioms part36
end Grid91.K4
