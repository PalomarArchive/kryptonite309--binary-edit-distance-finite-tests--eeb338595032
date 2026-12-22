module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part0 : k.Span 0 128 :=
  piece 0 16 ⋈
  piece 16 16 ⋈
  piece 32 16 ⋈
  piece 48 16 ⋈
  piece 64 16 ⋈
  piece 80 16 ⋈
  piece 96 16 ⋈
  piece 112 16
#print axioms part0
end Grid91.K4
