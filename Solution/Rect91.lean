module
public import Solution.Price91

/- Pair a rectangle with the transposed rectangle. Concatenation bounds
   its partition sum by the square root of the square partition sum. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput
noncomputable section
set_option autoImplicit false

theorem avg_cat (i j : Nat) (f : Bits → ℝ) :
    avg (i+j) f = avg i (fun a => avg j (fun b => f (a++b))) := by
  induction i generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add,avg,ih,avg.eq_2]
    simp only [List.cons_append,avg_mid]

theorem commute (i j : Nat) (f : Field2) :
    avg i (fun a => avg j (f a)) = avg j (fun b => avg i (fun a => f a b)) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    simp only [avg.eq_2,avg_mid]
    rw [ih,ih]

theorem avg_right (i : Nat) (f : Bits → ℝ) (r : ℝ) :
    avg i (fun a => f a * r) = avg i f * r := by
  simpa only [mul_comm r] using scaled_avg i r f

theorem rectangular (i j : Nat) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    E (fun a b => t^edit a b) i j ^ 2 ≤ E (fun a b => t^edit a b) (i+j) (i+j) := by
  let f : Field2 := fun a b => t^edit a b
  have sw : E f i j = E f j i := by
    unfold E
    rw [commute]
    have e (b) : (fun a => f a b) = f b := by funext a; unfold f; rw [Grid91.symm]
    simp only [e]
  change E f i j ^ 2 ≤ E f (i+j) (i+j)
  rw [pow_two,sw]
  conv_lhs => lhs; rw [← sw]
  have sm (a b c d : Bits) : f a b * f c d ≤ f (a++c) (b++d) := by
    unfold f
    rw [← pow_add]
    exact pow_le_pow_of_le_one ht.le ht' (edit_append a b c d)
  change E f i j * E f j i ≤ avg (i+j) (fun x => avg (i+j) (f x))
  rw [avg_cat]
  unfold E
  rw [← avg_right]
  apply avg_mono i
  intro a _
  rw [← scaled_avg]
  apply avg_mono j
  intro c _
  rw [Nat.add_comm i j,avg_cat,← avg_right]
  apply avg_mono j
  intro b _
  rw [← scaled_avg]
  exact avg_mono i fun d _ => sm a b c d

theorem rectangle_decay {x t r : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r)
    (bound : ∀ n : Nat, x^(2*n)*E (fun a b => t^edit a b) n n ≤ r^(2*n)) (i j : Nat) :
    E (mass x t) i j ≤ r^(i+j) := by
  let f : Field2 := fun a b => t^edit a b
  have a : E (mass x t) i j ≤ x^(i+j)*E f i j := by
    unfold E
    rw [← scaled_avg]
    refine avg_mono i fun u hu => ?_
    rw [← scaled_avg]
    exact avg_mono j fun v hv => by simp only [mass,hu,hv,f];exact le_rfl
  refine a.trans ?_
  have pos : 0 ≤ E f i j := E_nonneg (fun a b => pow_nonneg ht.le _) _ _
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:Nat) ≠ 0 by decide)).mp
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (i+j) 2]
  exact (mul_le_mul_of_nonneg_left (rectangular i j ht ht') (by positivity)).trans (bound _)

#print axioms rectangle_decay
end
end Grid91.Dual
