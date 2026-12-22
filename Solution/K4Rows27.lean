module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part27 : k.Span 3456 3584 :=
  piece 3456 16 ⋈
  piece 3472 16 ⋈
  piece 3488 16 ⋈
  piece 3504 16 ⋈
  piece 3520 16 ⋈
  piece 3536 16 ⋈
  piece 3552 16 ⋈
  piece 3568 16
#print axioms part27
end Grid91.K4
