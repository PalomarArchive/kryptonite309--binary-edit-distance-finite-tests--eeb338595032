module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part50 : k.Span 6400 6528 :=
  piece 6400 16 ⋈
  piece 6416 16 ⋈
  piece 6432 16 ⋈
  piece 6448 16 ⋈
  piece 6464 16 ⋈
  piece 6480 16 ⋈
  piece 6496 16 ⋈
  piece 6512 16
#print axioms part50
end Grid91.K4
