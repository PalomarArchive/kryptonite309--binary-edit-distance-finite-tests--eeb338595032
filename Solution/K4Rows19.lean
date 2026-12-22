module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part19 : k.Span 2432 2560 :=
  piece 2432 16 ⋈
  piece 2448 16 ⋈
  piece 2464 16 ⋈
  piece 2480 16 ⋈
  piece 2496 16 ⋈
  piece 2512 16 ⋈
  piece 2528 16 ⋈
  piece 2544 16
#print axioms part19
end Grid91.K4
