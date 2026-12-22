module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part7 : k.Span 896 1024 :=
  piece 896 16 ⋈
  piece 912 16 ⋈
  piece 928 16 ⋈
  piece 944 16 ⋈
  piece 960 16 ⋈
  piece 976 16 ⋈
  piece 992 16 ⋈
  piece 1008 16
#print axioms part7
end Grid91.K4
