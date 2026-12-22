module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part5 : k.Span 640 768 :=
  piece 640 16 ⋈
  piece 656 16 ⋈
  piece 672 16 ⋈
  piece 688 16 ⋈
  piece 704 16 ⋈
  piece 720 16 ⋈
  piece 736 16 ⋈
  piece 752 16
#print axioms part5
end Grid91.K4
