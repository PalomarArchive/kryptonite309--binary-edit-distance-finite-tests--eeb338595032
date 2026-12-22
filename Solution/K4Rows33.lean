module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part33 : k.Span 4224 4352 :=
  piece 4224 16 ⋈
  piece 4240 16 ⋈
  piece 4256 16 ⋈
  piece 4272 16 ⋈
  piece 4288 16 ⋈
  piece 4304 16 ⋈
  piece 4320 16 ⋈
  piece 4336 16
#print axioms part33
end Grid91.K4
