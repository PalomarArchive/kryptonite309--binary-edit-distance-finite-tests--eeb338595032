module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part17 : k.Span 2176 2304 :=
  piece 2176 16 ⋈
  piece 2192 16 ⋈
  piece 2208 16 ⋈
  piece 2224 16 ⋈
  piece 2240 16 ⋈
  piece 2256 16 ⋈
  piece 2272 16 ⋈
  piece 2288 16
#print axioms part17
end Grid91.K4
