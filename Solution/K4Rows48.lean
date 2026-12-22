module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part48 : k.Span 6144 6272 :=
  piece 6144 16 ⋈
  piece 6160 16 ⋈
  piece 6176 16 ⋈
  piece 6192 16 ⋈
  piece 6208 16 ⋈
  piece 6224 16 ⋈
  piece 6240 16 ⋈
  piece 6256 16
#print axioms part48
end Grid91.K4
