module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part11 : k.Span 1408 1536 :=
  piece 1408 16 ⋈
  piece 1424 16 ⋈
  piece 1440 16 ⋈
  piece 1456 16 ⋈
  piece 1472 16 ⋈
  piece 1488 16 ⋈
  piece 1504 16 ⋈
  piece 1520 16
#print axioms part11
end Grid91.K4
