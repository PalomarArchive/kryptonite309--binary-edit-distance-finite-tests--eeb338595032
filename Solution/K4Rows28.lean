module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part28 : k.Span 3584 3712 :=
  piece 3584 16 ⋈
  piece 3600 16 ⋈
  piece 3616 16 ⋈
  piece 3632 16 ⋈
  piece 3648 16 ⋈
  piece 3664 16 ⋈
  piece 3680 16 ⋈
  piece 3696 16
#print axioms part28
end Grid91.K4
