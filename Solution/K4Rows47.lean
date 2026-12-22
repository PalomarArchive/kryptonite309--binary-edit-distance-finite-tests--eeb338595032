module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part47 : k.Span 6016 6144 :=
  piece 6016 16 ⋈
  piece 6032 16 ⋈
  piece 6048 16 ⋈
  piece 6064 16 ⋈
  piece 6080 16 ⋈
  piece 6096 16 ⋈
  piece 6112 16 ⋈
  piece 6128 16
#print axioms part47
end Grid91.K4
