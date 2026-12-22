module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part30 : k.Span 3840 3968 :=
  piece 3840 16 ⋈
  piece 3856 16 ⋈
  piece 3872 16 ⋈
  piece 3888 16 ⋈
  piece 3904 16 ⋈
  piece 3920 16 ⋈
  piece 3936 16 ⋈
  piece 3952 16
#print axioms part30
end Grid91.K4
