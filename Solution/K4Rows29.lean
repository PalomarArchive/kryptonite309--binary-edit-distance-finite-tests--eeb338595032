module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part29 : k.Span 3712 3840 :=
  piece 3712 16 ⋈
  piece 3728 16 ⋈
  piece 3744 16 ⋈
  piece 3760 16 ⋈
  piece 3776 16 ⋈
  piece 3792 16 ⋈
  piece 3808 16 ⋈
  piece 3824 16
#print axioms part29
end Grid91.K4
