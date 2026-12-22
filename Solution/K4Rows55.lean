module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part55 : k.Span 7040 7168 :=
  piece 7040 16 ⋈
  piece 7056 16 ⋈
  piece 7072 16 ⋈
  piece 7088 16 ⋈
  piece 7104 16 ⋈
  piece 7120 16 ⋈
  piece 7136 16 ⋈
  piece 7152 16
#print axioms part55
end Grid91.K4
