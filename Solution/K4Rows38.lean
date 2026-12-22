module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part38 : k.Span 4864 4992 :=
  piece 4864 16 ⋈
  piece 4880 16 ⋈
  piece 4896 16 ⋈
  piece 4912 16 ⋈
  piece 4928 16 ⋈
  piece 4944 16 ⋈
  piece 4960 16 ⋈
  piece 4976 16
#print axioms part38
end Grid91.K4
