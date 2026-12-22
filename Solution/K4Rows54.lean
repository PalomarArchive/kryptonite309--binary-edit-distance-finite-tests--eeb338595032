module
public import Solution.K4Head
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
local infixr:65 " ⋈ " => k.merge
theorem part54 : k.Span 6912 7040 :=
  piece 6912 16 ⋈
  piece 6928 16 ⋈
  piece 6944 16 ⋈
  piece 6960 16 ⋈
  piece 6976 16 ⋈
  piece 6992 16 ⋈
  piece 7008 16 ⋈
  piece 7024 16
#print axioms part54
end Grid91.K4
