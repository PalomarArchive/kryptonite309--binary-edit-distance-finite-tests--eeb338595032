module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part2 : k.Span 256 384 :=
  piece 256 16 ⋈
  piece 272 16 ⋈
  piece 288 16 ⋈
  piece 304 16 ⋈
  piece 320 16 ⋈
  piece 336 16 ⋈
  piece 352 16 ⋈
  piece 368 16
#print axioms part2
end Grid91.K4
