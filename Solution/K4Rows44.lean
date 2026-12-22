module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part44 : k.Span 5632 5760 :=
  piece 5632 16 ⋈
  piece 5648 16 ⋈
  piece 5664 16 ⋈
  piece 5680 16 ⋈
  piece 5696 16 ⋈
  piece 5712 16 ⋈
  piece 5728 16 ⋈
  piece 5744 16
#print axioms part44
end Grid91.K4
