module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part1 : k.Span 128 256 :=
  piece 128 16 ⋈
  piece 144 16 ⋈
  piece 160 16 ⋈
  piece 176 16 ⋈
  piece 192 16 ⋈
  piece 208 16 ⋈
  piece 224 16 ⋈
  piece 240 16
#print axioms part1
end Grid91.K4
