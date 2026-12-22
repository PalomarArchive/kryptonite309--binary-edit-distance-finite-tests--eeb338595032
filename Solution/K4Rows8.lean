module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part8 : k.Span 1024 1152 :=
  piece 1024 16 ⋈
  piece 1040 16 ⋈
  piece 1056 16 ⋈
  piece 1072 16 ⋈
  piece 1088 16 ⋈
  piece 1104 16 ⋈
  piece 1120 16 ⋈
  piece 1136 16
#print axioms part8
end Grid91.K4
