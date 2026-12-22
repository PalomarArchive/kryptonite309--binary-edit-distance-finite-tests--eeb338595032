module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part13 : k.Span 1664 1792 :=
  piece 1664 16 ⋈
  piece 1680 16 ⋈
  piece 1696 16 ⋈
  piece 1712 16 ⋈
  piece 1728 16 ⋈
  piece 1744 16 ⋈
  piece 1760 16 ⋈
  piece 1776 16
#print axioms part13
end Grid91.K4
