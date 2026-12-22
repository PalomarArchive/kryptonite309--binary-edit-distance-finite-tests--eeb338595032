module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part26 : k.Span 3328 3456 :=
  piece 3328 16 ⋈
  piece 3344 16 ⋈
  piece 3360 16 ⋈
  piece 3376 16 ⋈
  piece 3392 16 ⋈
  piece 3408 16 ⋈
  piece 3424 16 ⋈
  piece 3440 16
#print axioms part26
end Grid91.K4
