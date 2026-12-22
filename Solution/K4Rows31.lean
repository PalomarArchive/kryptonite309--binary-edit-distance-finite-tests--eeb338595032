module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part31 : k.Span 3968 4096 :=
  piece 3968 16 ⋈
  piece 3984 16 ⋈
  piece 4000 16 ⋈
  piece 4016 16 ⋈
  piece 4032 16 ⋈
  piece 4048 16 ⋈
  piece 4064 16 ⋈
  piece 4080 16
#print axioms part31
end Grid91.K4
