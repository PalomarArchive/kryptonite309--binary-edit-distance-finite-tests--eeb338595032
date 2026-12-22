module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part49 : k.Span 6272 6400 :=
  piece 6272 16 ⋈
  piece 6288 16 ⋈
  piece 6304 16 ⋈
  piece 6320 16 ⋈
  piece 6336 16 ⋈
  piece 6352 16 ⋈
  piece 6368 16 ⋈
  piece 6384 16
#print axioms part49
end Grid91.K4
