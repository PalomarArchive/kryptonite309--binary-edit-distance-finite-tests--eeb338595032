module
public import Solution.Theory91

/- A bounded-ratio reverse to the binary AM-GM estimate. All exponents
   are natural numbers. No independence of the two optimal alignments
   before and after changing a letter is required. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput
noncomputable section
set_option autoImplicit false

theorem change_cost {x y : Bits} {k : Nat} (m : Align x y k) (u v : Bits) (a b : Bool)
    (e : x = u ++ (a::v)) : edit (u ++ (b::v)) y ≤ k+1 := by
  induction m generalizing u with
  | empty => cases u <;> simp at e
  | @delete x y k c m ih =>
    cases u with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      obtain ⟨_,rfl⟩ := e
      exact Nat.le.step (best (Align.delete b m))
    | cons d u =>
      simp only [List.cons_append,List.cons.injEq] at e
      have := ih u e.2
      exact le_trans (best (Align.delete d (attains _ _))) (Nat.add_le_add_right this 1)
  | insert d m ih =>
    exact le_trans (best (Align.insert d (attains _ _))) (Nat.add_le_add_right (ih u e) 1)
  | @diag x y k c d m ih =>
    cases u with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      obtain ⟨_,rfl⟩ := e
      exact le_trans (best (Align.diag b d m)) (by split <;> omega)
    | cons f u =>
      simp only [List.cons_append,List.cons.injEq] at e
      have := ih u e.2
      rw [List.cons_append,← e.1]
      exact le_trans (best (Align.diag c d (attains _ _))) (by omega)

def Smooth (t : ℝ) (f : Bits → ℝ) : Prop :=
  ∀ (u v : Bits) (a b : Bool), t*f (u ++ (a::v)) ≤ f (u ++ (b::v))

theorem smooth_weight {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (y : Bits) :
    Smooth t (fun x => t^edit x y) := by
  intro u v a b
  dsimp only
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_of_le_one ht.le ht' (change_cost (attains _ _) u v a b rfl)

theorem scaled_avg (n : Nat) (r : ℝ) (f) :
    avg n (fun x => r * f x) = r * avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg.eq_2,← ih]
    congr 1
    funext x
    ring

theorem smooth_avg {t : ℝ} {f : Field2} (h : ∀ y, Smooth t (fun x => f x y)) (n) :
    Smooth t (fun x => avg n (f x)) := by
  intro u v a b
  rw [← scaled_avg]
  exact avg_mono n fun y _ => h y u v a b

theorem square {t c a b : ℝ} (ht : 0 < t) (hc : (1+t)^2 ≤ 4*t*c^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (u : t*a ≤ b) (v : t*b ≤ a) :
    ((a+b)/2)^2 ≤ c^2*(a*b) := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*t by positivity)
  have m := mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)
  have n := mul_le_mul_of_nonneg_right hc (mul_nonneg ha hb)
  linarith only [m,n]

theorem reverse_cube {t c : ℝ} (ht : 0 < t) (hc : (1+t)^2 ≤ 4*t*c^2)
    (n : Nat) {f : Bits → ℝ} (a : ∀ x, 0 ≤ f x) (r : Smooth t f) :
    avg n f ^ (2^n) ≤ (c^n)^(2^n)*mult n f := by
  induction n generalizing f with
  | zero => simp [mult0,avg]
  | succ n ih =>
    let g := fun x => (f (false::x)+f (true::x))/2
    have nn (x) : 0 ≤ g x := div_nonneg (add_nonneg (a _) (a _)) (by norm_num)
    have rs : Smooth t g := by
      intro u v l b
      unfold g
      rw [← mul_div_assoc,mul_add]
      exact div_le_div_of_nonneg_right
        (add_le_add (r (false::u) v l b) (r (true::u) v l b)) (by norm_num)
    have middle : mult n (fun x => g x ^ 2) ≤
        mult n (fun x => c^2*(f (false::x)*f (true::x))) :=
      mult_mono n (fun x => sq_nonneg _) fun x _ =>
        square ht hc (a _) (a _) (r [] x false true) (r [] x true false)
    rw [mult_pow,mult_mul,mult_const,← mult_next] at middle
    change avg n g ^ (2^(n+1)) ≤ _
    rw [pow_succ (2:Nat),pow_mul,pow_mul]
    calc
      _ ≤ ((c^n)^(2^n)*mult n g)^2 :=
        pow_le_pow_left₀ (pow_nonneg (avg_nonneg n nn) _) (ih nn rs) _
      _ = ((c^n)^(2^n))^2 * (mult n g)^2 := mul_pow _ _ _
      _ ≤ ((c^n)^(2^n))^2 * ((c^2)^(2^n)*mult (n+1) f) :=
        mul_le_mul_of_nonneg_left middle (sq_nonneg _)
      _ = _ := by rw [pow_succ c n,mul_pow,mul_pow,← pow_mul c 2 (2^n),Nat.mul_comm 2 (2^n),pow_mul c (2^n)]; ring

theorem reverse_pair {t c : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hc : (1+t)^2 ≤ 4*t*c^2) (cp : 0 ≤ c) (n : Nat) :
    (E (fun x y => t^edit x y) n n)^(2^(2*n)) ≤
      (c^(2*n))^(2^(2*n))*t^sumDistances n := by
  let f : Field2 := fun x y => t^edit x y
  let g := fun x => avg n (f x)
  have nn (x y) : 0 ≤ f x y := pow_nonneg ht.le _
  have ag (x) : 0 ≤ g x := avg_nonneg _ (nn x)
  have sm (x) : Smooth t (f x) := by
    have z : f x = fun y => t^edit y x := by funext y; unfold f; rw [Grid91.symm]
    rw [z]; exact smooth_weight ht ht' x
  have h := reverse_cube ht hc n ag (smooth_avg (fun y => smooth_weight ht ht' y) n)
  have s : mult n (fun x => g x ^ (2^n)) ≤
      mult n (fun x => (c^n)^(2^n)*mult n (f x)) :=
    mult_mono n (fun x => pow_nonneg (ag x) _) fun x _ =>
      reverse_cube ht hc n (nn x) (sm x)
  rw [mult_pow,mult_mul,mult_const] at s
  change (mult n g)^(2^n) ≤ ((c^n)^(2^n))^(2^n)*bothProd n (fun x y => t^edit x y) at s
  rw [distance_prod] at s
  change (avg n g)^(2^(2*n)) ≤ _
  rw [two_mul n,pow_add (2:Nat),pow_mul,pow_mul]
  calc
    _ ≤ ((c^n)^(2^n)*mult n g)^(2^n) :=
      pow_le_pow_left₀ (pow_nonneg (avg_nonneg n ag) _) h _
    _ = ((c^n)^(2^n))^(2^n) * (mult n g)^(2^n) := mul_pow _ _ _
    _ ≤ ((c^n)^(2^n))^(2^n) * (((c^n)^(2^n))^(2^n)*t^sumDistances n) :=
      mul_le_mul_of_nonneg_left s (by positivity)
    _ = _ := by rw [pow_add c,mul_pow,mul_pow];ring

#print axioms reverse_cube
#print axioms reverse_pair
end
end Grid91.Dual
