module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part20 : k.Span 2560 2688 :=
  piece 2560 16 ⋈
  piece 2576 16 ⋈
  piece 2592 16 ⋈
  piece 2608 16 ⋈
  piece 2624 16 ⋈
  piece 2640 16 ⋈
  piece 2656 16 ⋈
  piece 2672 16
#print axioms part20
end Grid91.K4
