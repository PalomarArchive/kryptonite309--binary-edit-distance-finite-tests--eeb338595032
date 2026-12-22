module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part35 : k.Span 4480 4608 :=
  piece 4480 16 ⋈
  piece 4496 16 ⋈
  piece 4512 16 ⋈
  piece 4528 16 ⋈
  piece 4544 16 ⋈
  piece 4560 16 ⋈
  piece 4576 16 ⋈
  piece 4592 16
#print axioms part35
end Grid91.K4
