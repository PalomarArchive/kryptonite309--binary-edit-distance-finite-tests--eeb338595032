module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part42 : k.Span 5376 5504 :=
  piece 5376 16 ⋈
  piece 5392 16 ⋈
  piece 5408 16 ⋈
  piece 5424 16 ⋈
  piece 5440 16 ⋈
  piece 5456 16 ⋈
  piece 5472 16 ⋈
  piece 5488 16
#print axioms part42
end Grid91.K4
