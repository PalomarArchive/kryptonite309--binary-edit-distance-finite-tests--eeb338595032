module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part43 : k.Span 5504 5632 :=
  piece 5504 16 ⋈
  piece 5520 16 ⋈
  piece 5536 16 ⋈
  piece 5552 16 ⋈
  piece 5568 16 ⋈
  piece 5584 16 ⋈
  piece 5600 16 ⋈
  piece 5616 16
#print axioms part43
end Grid91.K4
