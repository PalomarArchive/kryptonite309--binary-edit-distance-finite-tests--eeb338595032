module
public import Solution.Flow91

/- The expected total on a layer is independent of the splitting rule.
   A geometric bound on the input controls every finite truncation. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput
noncomputable section
set_option autoImplicit false

theorem layer_zero (n : Nat) : layer (fun _ _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [layer,ih,zero_add]

theorem layer_le {F : Plane} (n : Nat) (U : ℝ)
    (bound : ∀ i j, i+j=n → F i j ≤ U) : layer F n ≤ (n+1:ℝ)*U := by
  induction n generalizing F with
  | zero => simpa [layer] using bound 0 0 rfl
  | succ n ih =>
    rw [layer]
    have h := ih (F := fun i j => F (i+1) j) (fun i j z => bound (i+1) j (by omega))
    push_cast
    exact (add_le_add (bound _ _ (by omega)) h).trans_eq (by ring)

def budget (r : ℝ) (n : Nat) := r^n*(1+n*(1-r))/(1-r)^2

theorem cycle {r : ℝ} (hr : r < 1) (n : Nat) :
    ((n:ℝ)+1)*r^n + budget r (n+1) = budget r n := by
  have h : 0 < 1-r := by linarith
  unfold budget
  rw [pow_succ]
  push_cast
  field_simp
  ring

theorem total_zero (A w : Field2) (n) : total (iterate A w 0) n = 0 := by
  have z : E (iterate A w 0) = fun _ _ => 0 := by
    funext i j; simp only [E,iterate,avg_const]
  rw [total,z,layer_zero]

theorem total_eq {w u : Field2} (hw : Routing w) (hu : Routing u) (A : Field2)
    (k n : Nat) : total (iterate A w k) n = total (iterate A u k) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [iterate,iterate,total_step hw,total_step hu,ih]

theorem controlled {w A : Field2} (hw : Routing w) {r : ℝ} (rp : 0 < r) (hr : r < 1)
    (h : ∀ i j, E A i j ≤ r^(i+j)) (k n : Nat) :
    total (iterate A w k) n ≤ budget r n := by
  induction k generalizing n with
  | zero =>
    rw [total_zero]
    have : 0 < 1-r := by linarith
    unfold budget
    positivity
  | succ k ih =>
    rw [iterate,total_step hw,← cycle hr n]
    refine add_le_add (layer_le n _ ?_) (ih _)
    intro i j ij
    simpa only [ij] using h i j

theorem point {f : Bits → ℝ} (nn : ∀ a, 0 ≤ f a) (u : Bits) :
    f u ≤ 2^u.length * avg u.length f := by
  induction u generalizing f with
  | nil => simp [avg]
  | cons b a ih =>
    let g := fun x => (f (false::x)+f (true::x))/2
    have nonneg (x) : 0 ≤ g x := by unfold g;exact div_nonneg (add_nonneg (nn _) (nn _)) (by norm_num)
    have h : f (b::a) ≤ 2*g a := by
      unfold g
      cases b <;> linarith only [nn (true::a),nn (false::a)]
    rw [List.length_cons,avg,pow_succ]
    exact (h.trans (mul_le_mul_of_nonneg_left (ih nonneg) (by norm_num : (0:ℝ) ≤ 2))).trans_eq
      (by unfold g;ring)

theorem point_pair {F : Field2} (nn : ∀ a b, 0 ≤ F a b) (a b : Bits) :
    F a b ≤ 2^(a.length+b.length) * total F (a.length+b.length) := by
  have x := point (nn a) b
  have y := point (f:= fun u => avg b.length (F u)) (fun u => avg_nonneg _ (nn u)) a
  have z := entry (E_nonneg nn) a.length b.length
  unfold total
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (by positivity))
  refine (x.trans (mul_le_mul_of_nonneg_left y (by positivity))).trans_eq ?_
  rw [pow_add]
  unfold E
  ring

theorem finite {w A : Field2} (hA : ∀ a b, 0 ≤ A a b) (hw : Routing w)
    {r : ℝ} (rp : 0 < r) (hr : r < 1) (h : ∀ i j, E A i j ≤ r^(i+j)) (a b) :
    BddAbove (Set.range fun k => iterate A w k a b) := by
  refine ⟨2^(a.length+b.length) * budget r (a.length+b.length),?_⟩
  rintro _ ⟨k,rfl⟩
  exact (point_pair (iterate_nn hA hw k) a b).trans
    (mul_le_mul_of_nonneg_left (controlled hw rp hr h k _) (by positivity))

#print axioms finite
end
end Grid91.Dual
