module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part16 : k.Span 2048 2176 :=
  piece 2048 16 ⋈
  piece 2064 16 ⋈
  piece 2080 16 ⋈
  piece 2096 16 ⋈
  piece 2112 16 ⋈
  piece 2128 16 ⋈
  piece 2144 16 ⋈
  piece 2160 16
#print axioms part16
end Grid91.K4
