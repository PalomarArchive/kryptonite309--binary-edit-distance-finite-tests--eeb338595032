module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part52 : k.Span 6656 6784 :=
  piece 6656 16 ⋈
  piece 6672 16 ⋈
  piece 6688 16 ⋈
  piece 6704 16 ⋈
  piece 6720 16 ⋈
  piece 6736 16 ⋈
  piece 6752 16 ⋈
  piece 6768 16
#print axioms part52
end Grid91.K4
