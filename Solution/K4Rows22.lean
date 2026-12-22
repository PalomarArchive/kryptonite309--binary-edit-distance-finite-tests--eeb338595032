module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part22 : k.Span 2816 2944 :=
  piece 2816 16 ⋈
  piece 2832 16 ⋈
  piece 2848 16 ⋈
  piece 2864 16 ⋈
  piece 2880 16 ⋈
  piece 2896 16 ⋈
  piece 2912 16 ⋈
  piece 2928 16
#print axioms part22
end Grid91.K4
