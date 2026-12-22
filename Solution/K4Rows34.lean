module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part34 : k.Span 4352 4480 :=
  piece 4352 16 ⋈
  piece 4368 16 ⋈
  piece 4384 16 ⋈
  piece 4400 16 ⋈
  piece 4416 16 ⋈
  piece 4432 16 ⋈
  piece 4448 16 ⋈
  piece 4464 16
#print axioms part34
end Grid91.K4
