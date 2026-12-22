module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part46 : k.Span 5888 6016 :=
  piece 5888 16 ⋈
  piece 5904 16 ⋈
  piece 5920 16 ⋈
  piece 5936 16 ⋈
  piece 5952 16 ⋈
  piece 5968 16 ⋈
  piece 5984 16 ⋈
  piece 6000 16
#print axioms part46
end Grid91.K4
