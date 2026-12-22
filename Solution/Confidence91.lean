module
public import Solution.Trials91

/- A confidence interval for the limiting constant, including the
   deterministic finite-length correction. The input law is a finite
   uniform product. No assertion concerns any particular sample file. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91
noncomputable section
set_option autoImplicit false

theorem weights {t : ℝ} (ht : 0 < t) (c : ℝ) (k m u : Nat) :
    ensemble k m (fun z =>
      (c^(2*k*m)*t^u / moment t k ^ m) * t^z +
      (c^(2*k*m)*t^u / moment t⁻¹ k ^ m) * (t⁻¹)^z) =
      2*c^(2*k*m)*t^u := by
  have l := moment_pos ht k
  have r := moment_pos (inv_pos.mpr ht) k
  rw [ensemble_sum k m (fun z => (c^(2*k*m)*t^u / moment t k ^ m) * t^z)
      (fun z => (c^(2*k*m)*t^u / moment t⁻¹ k ^ m) * (t⁻¹)^z),
    ensemble_scale,ensemble_scale,iid,iid,div_mul_cancel₀ _ (by positivity),
    div_mul_cancel₀ _ (by positivity)]
  ring

theorem low_total {k m u z : Nat} (hk : 0 < k) (hm : 0 < m)
    (low : ((z:ℝ)+u)/(k*m) < C91) : (z+u)*2^(2*k) ≤ sumDistances k*m := by
  have h := low.trans_le (per_length hk)
  have e := (normalize hk (Nat.mul_pos hk hm) (p:=z+u)).mp
    (by push_cast;exact h)
  have v : k*((z+u)*2^(2*k)) < k*(sumDistances k*m) := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using e
  exact (Nat.lt_of_mul_lt_mul_left v).le

theorem high_total {k m s u z : Nat} (hk : 0 < k) (hm : 0 < m)
    (bias : rate k-C91 ≤ 1/(s:ℝ))
    (high : C91 < ((z:ℝ)-u)/(k*m)-1/s) :
    sumDistances k*m+u*2^(2*k) ≤ z*2^(2*k) := by
  have h : rate k < ((z:ℝ)-u)/(k*m) := by linarith only [bias,high]
  unfold rate mean at h
  have v : (sumDistances k:ℝ)*m < ((z:ℝ)-u)*2^(2*k) := by
    field_simp at h
    linarith only [h]
  have w : (sumDistances k:ℝ)*m+u*2^(2*k) ≤ (z:ℝ)*2^(2*k) := by linarith only [v]
  exact_mod_cast w

/-- Two-sided probability of failing to cover the limiting mean.
The interval has a one-sided bias correction and two sampling tails. -/
theorem confidence (s k m u : Nat) (hs : 0 < s) (hk : 0 < k) (hm : 0 < m)
    (size : (k+1)*(s+1)^4*(2*s*(s+1)-1)^k ≤ s^4*(2*s*(s+1))^k)
    (t c : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (cp : 0 < c) (hc : (1+t)^2 ≤ 4*t*c^2) :
    ensemble k m (fun z => if ((z:ℝ)-u)/(k*m)-1/s ≤ C91 ∧ C91 ≤ ((z:ℝ)+u)/(k*m)
      then 0 else 1) ≤ 2*c^(2*k*m)*t^u := by
  have l := moment_pos ht k
  have r := moment_pos (inv_pos.mpr ht) k
  rw [← weights ht c]
  apply ensemble_le
  intro z
  split
  · positivity
  · rename_i miss
    by_cases hi : ((z:ℝ)-u)/(k*m)-1/s ≤ C91
    · have low : ((z:ℝ)+u)/(k*m) < C91 := lt_of_not_ge fun h => miss ⟨hi,h⟩
      have a := forward ht ht' cp hc k m z u (low_total hk hm low)
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact a
    · have big := high_total hk hm (error_bound s k hs hk size).2 (lt_of_not_ge hi)
      have a := backward ht ht' cp hc k m z u big
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
      exact a

#print axioms confidence
end
end Grid91.Dual
