module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part12 : k.Span 1536 1664 :=
  piece 1536 16 ⋈
  piece 1552 16 ⋈
  piece 1568 16 ⋈
  piece 1584 16 ⋈
  piece 1600 16 ⋈
  piece 1616 16 ⋈
  piece 1632 16 ⋈
  piece 1648 16
#print axioms part12
end Grid91.K4
