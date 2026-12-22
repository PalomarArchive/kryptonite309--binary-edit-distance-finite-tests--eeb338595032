module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part6 : k.Span 768 896 :=
  piece 768 16 ⋈
  piece 784 16 ⋈
  piece 800 16 ⋈
  piece 816 16 ⋈
  piece 832 16 ⋈
  piece 848 16 ⋈
  piece 864 16 ⋈
  piece 880 16
#print axioms part6
end Grid91.K4
