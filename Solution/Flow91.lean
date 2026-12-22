module
public import Solution.Rect91

/- Split the mass of each non-root vertex between its two predecessors.
   The split is allowed to depend on the entire pair of words. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput
noncomputable section
set_option autoImplicit false

def iterate (A w : Field2) : Nat → Field2
  | 0 => fun _ _ => 0
  | k+1 => step A w (iterate A w k)

def total (F : Field2) := layer (E F)

theorem split_flow (w H : Field2) (a b) : first w H a b + second w H a b = H a b := by
  unfold first second
  ring

theorem mono {w F G : Field2} (A : Field2) (hw : Routing w)
    (h : ∀ a b, F a b ≤ G a b) (a b) : step A w F a b ≤ step A w G a b := by
  have f (u v) : first w F u v ≤ first w G u v :=
    mul_le_mul_of_nonneg_left (h u v) (hw.1 u v).1
  have g (u v) : second w F u v ≤ second w G u v :=
    mul_le_mul_of_nonneg_left (h u v) (sub_nonneg.mpr (hw.1 u v).2)
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add (f _ _) (f _ _)) (by norm_num)))
    (div_le_div_of_nonneg_right (add_le_add (g _ _) (g _ _)) (by norm_num))

theorem iterate_inc {A w : Field2} (hA : ∀ a b, 0 ≤ A a b) (hw : Routing w)
    (k a b) : iterate A w k a b ≤ iterate A w (k+1) a b := by
  induction k generalizing a b with
  | zero => simpa [iterate,step,first,second] using hA a b
  | succ k ih => exact mono A hw ih a b

theorem iterate_nn {A w : Field2} (hA : ∀ a b, 0 ≤ A a b) (hw : Routing w)
    (k a b) : 0 ≤ iterate A w k a b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (iterate_inc hA hw _ a b)

theorem total_step {w : Field2} (hw : Routing w) (A H : Field2) (n : Nat) :
    total (step A w H) n = total A n + total H (n+1) := by
  let L := first w H
  let R := second w H
  have calc_E : E (step A w H) = fun i j =>
      E A i j + E L (i+1) j + E R i (j+1) := by
    funext i j
    unfold step
    simp only [E,avg.eq_2,avg_mid,L,R,avg_add]
  have add : E H = fun i j => E L i j + E R i j := by
    funext i j
    rw [← E_add]
    simp only [L,R,split_flow]
  have lx : E L 0 (n+1) = 0 := by
    change avg (n+1) (L []) = 0
    rw [avg]
    have z : (fun b => (L [] (false::b) + L [] (true::b))/2) = (fun _ => 0) := by
      funext b
      simp [L,first,hw.2.1 _ (List.cons_ne_nil _ _)]
    rw [z,avg_const]
  have ry : E R (n+1) 0 = 0 := by
    change avg (n+1) (fun a => R a []) = 0
    rw [avg]
    have z : (fun a => (R (false::a) [] + R (true::a) [])/2) = (fun _ => 0) := by
      funext a
      simp [R,second,hw.2.2 _ (List.cons_ne_nil _ _)]
    rw [z,avg_const]
  unfold total
  rw [calc_E,layer_add,layer_add,add,layer_add,layer.eq_2,layer_right (E R),lx,ry]
  ring

#print axioms total_step
end
end Grid91.Dual
