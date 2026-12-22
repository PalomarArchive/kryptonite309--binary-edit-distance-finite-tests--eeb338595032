module
public import Solution.Rounding91

/- The sample design illustrated in the companion material. Only its law
   and deterministic parameters are proved, not a particular data file. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91 Bounds
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1500000 in
theorem size_check : (2^22+1)*(370+1)^4*capQ (base 370-1) (base 370) 22 ≤
    370^4*scale := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem tail_check :
    2*capQ 33529865 33529856 26 * capQ (16752649^3) (16777216^3) 13 * 30000000 <
      scale^2 := by decide +kernel

theorem smooth_check : (1+(16752649:ℝ)/16777216)^2 ≤
    4*(16752649/16777216)*(33529865/33529856)^2 := by norm_num

/-- Under the uniform product law for eight independent pairs of length
4194304, the probability that this interval misses the limiting constant
is strictly below one in thirty million. The probability concerns the
rule, not any particular realization. -/
theorem design :
    ensemble 4194304 8 (fun z => if ((z:ℝ)-24576)/(4194304*8)-1/370 ≤ C91 ∧
      C91 ≤ ((z:ℝ)+24576)/(4194304*8) then 0 else 1) < 1/30000000 := by
  have s := enough_bits 370 22 (by decide) size_check
  have b := confidence 370 (2^22) 8 24576 (by decide) (by decide) (by decide) s
    (16752649/16777216) (33529865/33529856)
    (by positivity) (by norm_num) (by positivity) smooth_check
  have l := combined 33529865 33529856 16752649 16777216 26 13 30000000
    (by decide) (by decide) (by decide) tail_check
  rw [show (2:Nat)^26 = 2*2^22*8 by decide,show (3:Nat)*2^13 = 24576 by decide] at l
  have q := lt_of_le_of_lt b l
  rw [show (2:Nat)^22 = 4194304 by decide] at q
  simp only [Nat.cast_ofNat] at q
  exact q

#print axioms design
end
end Grid91.Dual
