module
public import Solution.Reverse91

/- An explicit price below any strict rational separation from C91. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91 Set
noncomputable section
set_option autoImplicit false

theorem per_length {n : Nat} (hn : 0 < n) : C91 ≤ rate n := by
  have bounded : BddBelow (rate '' Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact div_nonneg (mean_nonneg _) (Nat.cast_nonneg _)
  exact csInf_le bounded ⟨n, hn, rfl⟩

theorem reserve {p q : Nat} (hq : 0 < q) (gap : (p:ℝ)/q < C91) :
    ∃ k : Nat, 0 < k ∧ ((p:ℝ)*k+2) ≤ C91*(q*k) := by
  have h : (0:ℝ) < C91*q-p := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mp gap)
  obtain ⟨k,hk⟩ := exists_nat_gt (2/(C91*q-p))
  have kp : (0:ℝ) < k := lt_trans (by positivity) hk
  refine ⟨k,by exact_mod_cast kp,?_⟩
  linarith only [(div_lt_iff₀ h).mp hk]

theorem separation {s v : Nat} (hs : 0 < s) (hv : (v:ℝ) ≤ C91*s) (n : Nat) :
    v*n*2^(2*n) ≤ sumDistances n*s := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0:ℝ) < n := by positivity
  have hn' : (v:ℝ) ≤ rate n * s :=
    hv.trans (mul_le_mul_of_nonneg_right (per_length (by omega)) (by positivity))
  unfold rate mean at hn'
  have ha := (le_div_iff₀ hp).mp (show (v:ℝ) ≤
      ((sumDistances n : ℝ)/2^(2*n)*s)/n by rw [mul_div_right_comm]; exact hn')
  rw [div_mul_eq_mul_div] at ha
  have he := (le_div_iff₀ (show (0:ℝ) < 2^(2*n) by positivity)).mp ha
  exact_mod_cast he

theorem bernoulli {d : ℝ} (dp : 0 < d) (le : d ≤ 1) (n : Nat) :
    1 - (n:ℝ)*d ≤ (1-d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    exact le_trans (by nlinarith only [show 0 ≤ (n:ℝ)*d^2 by positivity])
      (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr le))

theorem small_price (s : Nat) (hs : 0 < s) :
    ∃ a c : ℝ, 0 < a ∧ a < 1 ∧ 0 < c ∧ c*a < 1 ∧
      (1+a^(2*s))^2 ≤ 4*a^(2*s)*c^2 := by
  let d : ℝ := 1/(16*(s:ℝ)^2)
  let a : ℝ := 1-d
  let c : ℝ := 1+d/2
  have dp : 0 < d := by unfold d; positivity
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have dval : (s:ℝ)^2*d = 1/16 := by
    unfold d
    field_simp
  have sd : (s:ℝ)*d ≤ 1/16 := by
    rw [← dval]
    exact mul_le_mul_of_nonneg_right (by nlinarith) dp.le
  have d16 : d ≤ 1/16 := le_trans (le_mul_of_one_le_left dp.le s1) sd
  have ap : 0 < a := by unfold a;linarith
  have ar : a < 1 := by unfold a;linarith
  have cp : 0 < c := by unfold c;linarith
  have bern : 1 - (s:ℝ)*d ≤ a^s := bernoulli dp (by linarith) s
  have up : a^s ≤ 1 := pow_le_one₀ ap.le ar.le
  have near : (1-a^s)^2 ≤ (s*d)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr up) (by linarith) _
  have small : (s*d)^2 ≤ d*a^s := by
    rw [mul_pow,pow_two d,← mul_assoc,dval]
    nlinarith only [dp,bern,sd]
  have bound : 1+(a^s)^2 ≤ 2*(a^s)*c := by
    unfold c
    linarith only [near.trans small]
  refine ⟨a,c,ap,ar,cp,by unfold a c;nlinarith,?_⟩
  rw [Nat.mul_comm 2 s,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) bound 2).trans_eq (by ring)

theorem separate_price {p q k : Nat} (hq : 0 < q) {a : ℝ} (ha : 0 < a) (ar : a < 1) :
    1 < (1/a^(p*k+1))^(2*q)*(a^(2*(q*k)))^p := by
  rw [div_pow,one_pow,one_div,inv_mul_eq_div,lt_div_iff₀ (by positivity),one_mul,
    ← pow_mul,← pow_mul]
  refine lt_of_le_of_lt (pow_le_pow_of_le_one ha.le ar.le
    (show 2*(q*k)*p+1 ≤ (p*k+1)*(2*q) by ring_nf; omega)) ?_
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (by positivity) ar

theorem diagonal_decay {s u : Nat} (hs : 0 < s) (hv : ((u+1:Nat):ℝ) ≤ C91*s)
    {a c : ℝ} (ap : 0 < a) (ar : a < 1) (cp : 0 < c)
    (hc : (1+a^(2*s))^2 ≤ 4*a^(2*s)*c^2) (n : Nat) :
    (1/a^u)^(2*n) * E (fun x y => (a^(2*s))^edit x y) n n ≤ (c*a)^(2*n) := by
  have h := reverse_pair (show 0 < a^(2*s) by positivity)
    (pow_le_one₀ ap.le ar.le) hc cp.le n
  have exp : (u+1)*(2*n)*(2^(2*n)) ≤ 2*s*sumDistances n := by
    have z := separation hs hv n
    rw [show (u+1)*(2*n)*2^(2*n) = 2*((u+1)*n*2^(2*n)) by ring,
        show 2*s*sumDistances n = 2*(sumDistances n*s) by ring]
    exact Nat.mul_le_mul_left 2 z
  have f : (a^(2*s))^sumDistances n ≤ ((a^(u+1))^(2*n))^(2^(2*n)) := by
    rw [← pow_mul,← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one ap.le ar.le (by rw [← Nat.mul_assoc];exact exp)
  rw [div_pow,one_pow,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (E_nonneg (fun _ _ => by positivity) _ _) (by positivity)
    (show (2:Nat)^(2*n) ≠ 0 by positivity)).mp
  refine (h.trans (mul_le_mul_of_nonneg_left f (by positivity))).trans_eq ?_
  rw [← mul_pow,← mul_pow,pow_succ,← mul_pow]
  ring

theorem prices {p q : Nat} (hq : 0 < q) (gap : (p:ℝ)/q < C91) :
    ∃ x t r : ℝ, 0 < x ∧ 0 < t ∧ t ≤ 1 ∧ 0 < r ∧ r < 1 ∧ 1 < x^(2*q)*t^p ∧
      ∀ n : Nat, x^(2*n)*E (fun a b => t^edit a b) n n ≤ r^(2*n) := by
  obtain ⟨k,hk,sep⟩ := reserve hq gap
  have hs := Nat.mul_pos hq hk
  obtain ⟨a,c,ap,ar,cp,cr,hc⟩ := small_price (q*k) hs
  have h : (((p*k+1)+1:Nat):ℝ) ≤ C91*(↑(q*k : Nat)) := by push_cast;linarith only [sep]
  exact ⟨1/a^(p*k+1),a^(2*(q*k)),c*a,by positivity,by positivity,
    pow_le_one₀ ap.le ar.le,by positivity,cr,separate_price hq ap ar,diagonal_decay hs h ap ar cp hc⟩

#print axioms prices
end
end Grid91.Dual
