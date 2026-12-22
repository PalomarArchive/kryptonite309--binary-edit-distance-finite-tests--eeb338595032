module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part9 : k.Span 1152 1280 :=
  piece 1152 16 ⋈
  piece 1168 16 ⋈
  piece 1184 16 ⋈
  piece 1200 16 ⋈
  piece 1216 16 ⋈
  piece 1232 16 ⋈
  piece 1248 16 ⋈
  piece 1264 16
#print axioms part9
end Grid91.K4
