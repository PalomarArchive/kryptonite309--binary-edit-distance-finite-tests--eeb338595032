module
public import Solution.Finite91

/- An exact two-sided confidence rule for a fixed experiment. These are
   finite averages over all words, with no randomness assumption on a file. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91
noncomputable section
set_option autoImplicit false

theorem smooth_inverse {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (y : Bits) :
    Smooth t (fun x => (t⁻¹)^edit x y) := by
  intro u v a b
  have g := smooth_weight ht ht' y u v b a
  dsimp only at g ⊢
  rw [inv_pow,inv_pow,← one_div,← one_div,mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact g

theorem reverse_up {t c : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hc : (1+t)^2 ≤ 4*t*c^2) (cp : 0 ≤ c) (n : Nat) :
    (E (fun x y => (t⁻¹)^edit x y) n n)^(2^(2*n)) ≤
      (c^(2*n))^(2^(2*n))*(t⁻¹)^sumDistances n := by
  let f : Field2 := fun x y => (t⁻¹)^edit x y
  let g := fun x => avg n (f x)
  have nn (x y) : 0 ≤ f x y := pow_nonneg (inv_pos.mpr ht).le _
  have ag (x) : 0 ≤ g x := avg_nonneg _ (nn x)
  have sm (x) : Smooth t (f x) := by
    have z : f x = fun y => (t⁻¹)^edit y x := by funext y; unfold f; rw [Grid91.symm]
    rw [z]; exact smooth_inverse ht ht' x
  have h := reverse_cube ht hc n ag (smooth_avg (fun y => smooth_inverse ht ht' y) n)
  have s : mult n (fun x => g x ^ (2^n)) ≤
      mult n (fun x => (c^n)^(2^n)*mult n (f x)) :=
    mult_mono n (fun x => pow_nonneg (ag x) _) fun x _ =>
      reverse_cube ht hc n (nn x) (sm x)
  rw [mult_pow,mult_mul,mult_const] at s
  change (mult n g)^(2^n) ≤ ((c^n)^(2^n))^(2^n)*bothProd n (fun x y => (t⁻¹)^edit x y) at s
  rw [distance_prod] at s
  change (avg n g)^(2^(2*n)) ≤ _
  rw [two_mul n,pow_add (2:Nat),pow_mul,pow_mul]
  calc
    _ ≤ ((c^n)^(2^n)*mult n g)^(2^n) :=
      pow_le_pow_left₀ (pow_nonneg (avg_nonneg n ag) _) h _
    _ = ((c^n)^(2^n))^(2^n) * (mult n g)^(2^n) := mul_pow _ _ _
    _ ≤ ((c^n)^(2^n))^(2^n) * (((c^n)^(2^n))^(2^n)*(t⁻¹)^sumDistances n) :=
      mul_le_mul_of_nonneg_left s (by positivity)
    _ = _ := by rw [pow_add c,mul_pow,mul_pow];ring

theorem ensemble_le (k m : Nat) {f g : Nat → ℝ} (h : ∀ z, f z ≤ g z) :
    ensemble k m f ≤ ensemble k m g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
    rw [ensemble,ensemble]
    exact on_sizes fun a b _ _ => ih fun z => h _

theorem ensemble_sum (k m : Nat) (f g : Nat → ℝ) :
    ensemble k m (fun z => f z + g z) = ensemble k m f + ensemble k m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [ensemble,ensemble.eq_2,ensemble.eq_2,← E_add]
    congr 1
    funext a b
    exact ih (fun z => f (edit a b + z)) (fun z => g (edit a b + z))

theorem ensemble_scale (k m : Nat) (r : ℝ) (f : Nat → ℝ) :
    ensemble k m (fun z => r*f z) = r*ensemble k m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [ensemble,ensemble.eq_2,← E_scale]
    congr 1
    funext a b
    exact ih (fun z => f (edit a b + z))

theorem iid (k m : Nat) (t : ℝ) : ensemble k m (fun z => t^z) = moment t k ^ m := by
  induction m with
  | zero => simp [ensemble]
  | succ m ih =>
    rw [ensemble,pow_succ']
    simp only [pow_add,ensemble_scale,ih,E,avg_right,moment]

theorem forward {t c : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (cp : 0 < c)
    (h : (1+t)^2 ≤ 4*t*c^2) (k m z u : Nat)
    (small : (z+u)*2^(2*k) ≤ sumDistances k*m) :
    moment t k ^ m ≤ c^(2*k*m)*t^u*t^z := by
  have p := moment_pos ht k
  have r := pow_le_pow_left₀ (pow_nonneg p.le (2^(2*k))) (reverse_pair ht ht' h cp.le k) m
  change (moment t k ^ (2^(2*k)))^m ≤ _ at r
  rw [mul_pow,← pow_mul (moment t k),← pow_mul (c^(2*k)),← pow_mul t,
      Nat.mul_comm (2^(2*k)) m,pow_mul (moment t k),pow_mul (c^(2*k)),← pow_mul c (2*k) m] at r
  have l := pow_le_pow_of_le_one ht.le ht' small
  rw [pow_mul t (z+u),pow_add t] at l
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:Nat)^(2*k)≠0 by positivity)).mp
  exact (r.trans (mul_le_mul_of_nonneg_left l (by positivity))).trans_eq
    (by rw [← mul_pow,mul_comm (t^z),← mul_assoc])

theorem backward {t c : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (cp : 0 < c)
    (h : (1+t)^2 ≤ 4*t*c^2) (k m z u : Nat)
    (big : sumDistances k*m+u*2^(2*k) ≤ z*2^(2*k)) :
    moment t⁻¹ k ^ m ≤ c^(2*k*m)*t^u*(t⁻¹)^z := by
  have p := moment_pos (inv_pos.mpr ht) k
  have r := pow_le_pow_left₀ (pow_nonneg p.le (2^(2*k))) (reverse_up ht ht' h cp.le k) m
  change (moment t⁻¹ k ^ (2^(2*k)))^m ≤ _ at r
  rw [mul_pow,← pow_mul (moment t⁻¹ k),← pow_mul (c^(2*k)),← pow_mul (t⁻¹),
      Nat.mul_comm (2^(2*k)) m,pow_mul (moment t⁻¹ k),pow_mul (c^(2*k)),← pow_mul c (2*k) m] at r
  have l : (t⁻¹)^(sumDistances k*m) ≤ (t^u*(t⁻¹)^z)^(2^(2*k)) := by
    rw [mul_pow,← pow_mul,← pow_mul,inv_pow,inv_pow,← one_div,← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (t^(u*2^(2*k))),← pow_add]
    exact pow_le_pow_of_le_one ht.le ht' big
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:Nat)^(2*k)≠0 by positivity)).mp
  exact (r.trans (mul_le_mul_of_nonneg_left l (by positivity))).trans_eq
    (by rw [← mul_pow,← mul_assoc])

#print axioms forward
#print axioms backward
#print axioms iid
end
end Grid91.Dual
