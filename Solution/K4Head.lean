module
public import Solution.K4Data
public import Solution.Finish91
@[expose] public section
namespace Grid91.K4
open Tail
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
open Colour

theorem mirrored : Mirrored table := by
  constructor
  · intro i r
    dsimp only [table]
    rw [reflected_decode,reflected_decode]
    rfl
  · intro s h
    have head : ((Colour.flip s).1.headD (false,0)).1 = !((s.1.headD (false,0)).1) := by
      rcases s with ⟨a,c⟩
      cases a
      · exact False.elim (h rfl)
      · rfl
    dsimp only [table]
    rw [head]
    simp only [Colour.flip,reflected]

theorem sizes : rowSize ∧ rankSize := by decide +kernel
theorem initial : k.ready 7242 := by decide +kernel

theorem piece (a n : Nat) (ok : k.sectionOK a n := by decide +kernel) :
    k.Span a (a+n) := k.section_sound ok

theorem closes (rows : k.Span 0 7242) : (691 : ℝ) / 2500 < Edit91.C91 :=
  k.conclusion mirrored initial rows (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms closes
#print axioms initial
end Grid91.K4
