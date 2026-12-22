module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part24 : k.Span 3072 3200 :=
  piece 3072 16 ⋈
  piece 3088 16 ⋈
  piece 3104 16 ⋈
  piece 3120 16 ⋈
  piece 3136 16 ⋈
  piece 3152 16 ⋈
  piece 3168 16 ⋈
  piece 3184 16
#print axioms part24
end Grid91.K4
