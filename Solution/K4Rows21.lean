module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part21 : k.Span 2688 2816 :=
  piece 2688 16 ⋈
  piece 2704 16 ⋈
  piece 2720 16 ⋈
  piece 2736 16 ⋈
  piece 2752 16 ⋈
  piece 2768 16 ⋈
  piece 2784 16 ⋈
  piece 2800 16
#print axioms part21
end Grid91.K4
