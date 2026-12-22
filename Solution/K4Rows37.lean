module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part37 : k.Span 4736 4864 :=
  piece 4736 16 ⋈
  piece 4752 16 ⋈
  piece 4768 16 ⋈
  piece 4784 16 ⋈
  piece 4800 16 ⋈
  piece 4816 16 ⋈
  piece 4832 16 ⋈
  piece 4848 16
#print axioms part37
end Grid91.K4
