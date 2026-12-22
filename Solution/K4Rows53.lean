module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part53 : k.Span 6784 6912 :=
  piece 6784 16 ⋈
  piece 6800 16 ⋈
  piece 6816 16 ⋈
  piece 6832 16 ⋈
  piece 6848 16 ⋈
  piece 6864 16 ⋈
  piece 6880 16 ⋈
  piece 6896 16
#print axioms part53
end Grid91.K4
