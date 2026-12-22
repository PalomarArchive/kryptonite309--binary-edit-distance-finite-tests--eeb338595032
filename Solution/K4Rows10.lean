module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part10 : k.Span 1280 1408 :=
  piece 1280 16 ⋈
  piece 1296 16 ⋈
  piece 1312 16 ⋈
  piece 1328 16 ⋈
  piece 1344 16 ⋈
  piece 1360 16 ⋈
  piece 1376 16 ⋈
  piece 1392 16
#print axioms part10
end Grid91.K4
