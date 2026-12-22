module
public import Solution.Square91

/- Finite-size error from the same one-square criterion. We compare
   integer powers directly, with no logarithms or real powers. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91
noncomputable section
set_option autoImplicit false

theorem narrow {p q s k : Nat} (hq : 0 < q) (hs : 0 < s) (hk : 0 < k)
    (gap : (p:ℝ)/q+1/s < rate k) :
    (p*s+q)*k*2^(2*k) < sumDistances k*(q*s) := by
  apply (normalize hk (Nat.mul_pos hq hs)).mp
  push_cast
  exact lt_of_eq_of_lt (by field_simp) gap

theorem discount_lt {a : ℝ} (ap : 0 < a) (ar : a < 1)
    {u v : Nat} (e : u < v) : a^v < a^u := by
  exact lt_of_le_of_lt (pow_le_pow_of_le_one ap.le ar.le (show u+1 ≤ v from e))
    (by rw [pow_succ];exact mul_lt_of_lt_one_right (by positivity) ar)

theorem threshold {p q s k : Nat} (hq : 0 < q) (hs : 0 < s) (hk : 0 < k)
    {a c : ℝ} (ap : 0 < a) (ar : a < 1) (cp : 0 < c)
    (h : (1+a^(2*s))^2 ≤ 4*a^(2*s)*c^2)
    (enough : (k+1:ℝ)*(c*a)^k ≤ (a^(2*s))^2)
    (gap : (p:ℝ)/q+1/s < rate k) :
    ((k+1:ℝ)^2 * moment (a^(2*s)) k)^q < (a^(2*s))^(p*k+4*q) := by
  let D : Nat := 2^(2*k)
  let t := a^(2*s)
  let z := (k+1:ℝ)^2 * moment t k
  have tp : 0 < t := by unfold t;positivity
  have tr : t ≤ 1 := pow_le_one₀ ap.le ar.le
  have zp : 0 < z := mul_pos (by positivity) (moment_pos tp k)
  have b : moment t k ^ D ≤ (c^(2*k))^D*t^sumDistances k :=
    reverse_pair tp tr h cp.le k
  have e : (k+1:ℝ)^2 * c^(2*k) * a^(2*k) ≤ t^4 := by
    have l := pow_le_pow_left₀ (by positivity) enough 2
    change ((k+1:ℝ)*(c*a)^k)^2 ≤ (t^2)^2 at l
    rw [mul_pow,← pow_mul (c*a),Nat.mul_comm k 2,mul_pow c a,← pow_mul t] at l
    rw [mul_assoc]
    exact l
  have first : (z*a^(2*k))^D ≤ (t^4)^D*t^sumDistances k := by
    calc
      _ = ((k+1:ℝ)^2)^D * (moment t k)^D * (a^(2*k))^D := by unfold z;rw [mul_pow,mul_pow]
      _ ≤ ((k+1:ℝ)^2)^D * ((c^(2*k))^D*t^sumDistances k) * (a^(2*k))^D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)
      _ = ((k+1:ℝ)^2*c^(2*k)*a^(2*k))^D * t^sumDistances k := by simp only [mul_pow];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e D) (by positivity)
  have exponent : (2*s)*(p*k)*D + (2*k)*q*D < (2*s)*(sumDistances k)*q := by
    have l := Nat.mul_lt_mul_of_pos_left (narrow hq hs hk gap) (show 0 < 2 by decide)
    unfold D
    linarith only [l]
  have spare : (t^sumDistances k)^q < (t^(p*k))^D * ((a^(2*k))^q)^D := by
    unfold t
    simp only [← pow_mul,← pow_add]
    exact discount_lt ap ar exponent
  change z^q < t^(p*k+4*q)
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (show D ≠ 0 by unfold D;positivity)).mp
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ ((a^(2*k))^q)^D by positivity)
  calc
    _ = ((z*a^(2*k))^D)^q := by rw [← mul_pow,← mul_pow,← pow_mul,← pow_mul,Nat.mul_comm q D]
    _ ≤ ((t^4)^D*t^sumDistances k)^q := pow_le_pow_left₀ (by positivity) first q
    _ = ((t^4)^D)^q*(t^sumDistances k)^q := mul_pow _ _ _
    _ < ((t^4)^D)^q*((t^(p*k))^D*((a^(2*k))^q)^D) :=
        mul_lt_mul_of_pos_left spare (by positivity)
    _ = _ := by rw [pow_add t, pow_mul t 4, mul_pow, ← pow_mul (t^4),Nat.mul_comm D q,pow_mul]; ring

theorem lower_one {p q s k : Nat} (hq : 0 < q) (hs : 0 < s) (hk : 0 < k)
    {a c : ℝ} (ap : 0 < a) (ar : a < 1) (cp : 0 < c)
    (h : (1+a^(2*s))^2 ≤ 4*a^(2*s)*c^2)
    (enough : (k+1:ℝ)*(c*a)^k ≤ (a^(2*s))^2)
    (gap : (p:ℝ)/q+1/s < rate k) : (p:ℝ)/q < C91 :=
  single hq hk (by positivity) (pow_le_one₀ ap.le ar.le)
    (threshold hq hs hk ap ar cp h enough gap)

theorem nonneg_constant : 0 ≤ C91 :=
  ge_of_tendsto converges (Filter.Eventually.of_forall fun i =>
    div_nonneg (mean_nonneg i) (Nat.cast_nonneg _))

theorem gap_fraction {y z : ℝ} (h : y < z) (nn : 0 ≤ y) :
    ∃ p q : Nat, 0 < q ∧ y < (p:ℝ)/q ∧ (p:ℝ)/q < z := by
  have pos := sub_pos.mpr h
  obtain ⟨q,hq⟩ := exists_nat_gt (1/(z-y))
  have qp : (0:ℝ) < q := lt_trans (by positivity) hq
  refine ⟨⌊y*q⌋₊+1,q,by exact_mod_cast qp,?_,?_⟩
  · rw [lt_div_iff₀ qp]
    push_cast
    exact Nat.lt_floor_add_one _
  · rw [div_lt_iff₀ qp]
    push_cast
    linarith only [Nat.floor_le (mul_nonneg nn qp.le),(div_lt_iff₀ pos).mp hq]

theorem precision {s k : Nat} (hs : 0 < s) (hk : 0 < k)
    {a c : ℝ} (ap : 0 < a) (ar : a < 1) (cp : 0 < c)
    (h : (1+a^(2*s))^2 ≤ 4*a^(2*s)*c^2)
    (enough : (k+1:ℝ)*(c*a)^k ≤ (a^(2*s))^2) :
    0 ≤ rate k - C91 ∧ rate k - C91 ≤ 1/(s:ℝ) := by
  refine ⟨sub_nonneg.mpr (per_length hk),?_⟩
  by_contra! bad
  obtain ⟨p,q,hq,lo,hi⟩ := gap_fraction (show C91 < rate k - 1/(s:ℝ) by linarith) nonneg_constant
  exact (not_lt_of_ge lo.le) (lower_one hq hs hk ap ar cp h enough (by linarith only [hi]))

#print axioms threshold
#print axioms precision
end
end Grid91.Dual
