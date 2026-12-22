module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part15 : k.Span 1920 2048 :=
  piece 1920 16 ⋈
  piece 1936 16 ⋈
  piece 1952 16 ⋈
  piece 1968 16 ⋈
  piece 1984 16 ⋈
  piece 2000 16 ⋈
  piece 2016 16 ⋈
  piece 2032 16
#print axioms part15
end Grid91.K4
