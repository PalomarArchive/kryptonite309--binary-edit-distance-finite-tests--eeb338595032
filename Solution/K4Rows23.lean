module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part23 : k.Span 2944 3072 :=
  piece 2944 16 ⋈
  piece 2960 16 ⋈
  piece 2976 16 ⋈
  piece 2992 16 ⋈
  piece 3008 16 ⋈
  piece 3024 16 ⋈
  piece 3040 16 ⋈
  piece 3056 16
#print axioms part23
end Grid91.K4
