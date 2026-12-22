module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part51 : k.Span 6528 6656 :=
  piece 6528 16 ⋈
  piece 6544 16 ⋈
  piece 6560 16 ⋈
  piece 6576 16 ⋈
  piece 6592 16 ⋈
  piece 6608 16 ⋈
  piece 6624 16 ⋈
  piece 6640 16
#print axioms part51
end Grid91.K4
