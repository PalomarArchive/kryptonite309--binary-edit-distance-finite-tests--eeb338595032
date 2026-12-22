module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part39 : k.Span 4992 5120 :=
  piece 4992 16 ⋈
  piece 5008 16 ⋈
  piece 5024 16 ⋈
  piece 5040 16 ⋈
  piece 5056 16 ⋈
  piece 5072 16 ⋈
  piece 5088 16 ⋈
  piece 5104 16
#print axioms part39
end Grid91.K4
