module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part14 : k.Span 1792 1920 :=
  piece 1792 16 ⋈
  piece 1808 16 ⋈
  piece 1824 16 ⋈
  piece 1840 16 ⋈
  piece 1856 16 ⋈
  piece 1872 16 ⋈
  piece 1888 16 ⋈
  piece 1904 16
#print axioms part14
end Grid91.K4
