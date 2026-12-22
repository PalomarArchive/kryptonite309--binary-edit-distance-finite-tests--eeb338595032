module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part56 : k.Span 7168 7242 :=
  piece 7168 16 ⋈
  piece 7184 16 ⋈
  piece 7200 16 ⋈
  piece 7216 16 ⋈
  piece 7232 10
#print axioms part56
end Grid91.K4
