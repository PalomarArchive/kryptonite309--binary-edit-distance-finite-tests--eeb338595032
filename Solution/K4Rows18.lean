module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part18 : k.Span 2304 2432 :=
  piece 2304 16 ⋈
  piece 2320 16 ⋈
  piece 2336 16 ⋈
  piece 2352 16 ⋈
  piece 2368 16 ⋈
  piece 2384 16 ⋈
  piece 2400 16 ⋈
  piece 2416 16
#print axioms part18
end Grid91.K4
