module
public import Solution.Dual91

/- At fixed nonnegative input, passing from signed potentials to
   nonnegative ones costs nothing when arbitrary word histories are allowed. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Set
noncomputable section
set_option autoImplicit false

theorem layer_list (F : Plane) (n) :
    ((List.range (n+1)).map fun i => F i (n-i)).sum = layer F n := by
  induction n generalizing F with
  | zero => simp [layer]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,layer,← ih]
    simp only [List.map_map,Function.comp_def,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

theorem tri_sum (A : Field2) (n) :
    triangle A n = ((List.range (n+1)).map (total A)).sum := by
  unfold triangle total
  simp only [layer_list]

theorem tri_step (A : Field2) (n) :
    triangle A (n+1) = triangle A n + total A (n+1) := by
  rw [tri_sum,tri_sum,List.range_succ,List.map_append,List.sum_append]
  simp

theorem tri_zero (A : Field2) : triangle A 0 = total A 0 := by
  rw [tri_sum]
  simp

theorem payment {A L R : Field2} {K} (h : Plan A L R K) (n : Nat) :
    triangle A n ≤ K := by
  let H : Field2 := fun a b => L a b + R a b
  have eh : E H = fun i j => E L i j + E R i j := by
    funext i j; exact E_add L R i j
  have move (m) : total A m + total H (m+1) ≤
      total H m + (E L 0 (m+1) + E R (m+1) 0) := by
    have drift (i j) : E A i j + E L (i+1) j + E R i (j+1) ≤ E L i j + E R i j := by
      have t : E (fun x y => A x y + (L (false::x) y+L (true::x) y)/2 +
          (R x (false::y)+R x (true::y))/2) i j ≤ E (fun x y => L x y + R x y) i j :=
        avg_mono i fun x _ => avg_mono j fun y _ => h.2.2 x y
      rw [E_add,E_add,E_add] at t
      simpa only [E,avg,avg_mid] using t
    have t := layer_mono drift m
    rw [layer_add,layer_add,layer_add] at t
    unfold total
    rw [eh,layer_add,layer_add,layer.eq_2,layer_right (E R)]
    linarith only [t]
  have claim (m) : triangle A m + total H (m+1) ≤ inflow L R (m+1) := by
    induction m with
    | zero =>
      rw [tri_zero,inflow_succ]
      exact move 0
    | succ m ih =>
      rw [tri_step,inflow_succ L R (m+1)]
      linarith only [ih, move (m+1)]
  have hn : 0 ≤ total H (n+1) := layer_nonneg (E_nonneg h.1) _
  exact (le_add_of_nonneg_right hn).trans ((claim n).trans (h.2.1 _))

theorem increment {w : Field2} (hw : Routing w) (A : Field2) (k n) :
    total (iterate A w (k+1)) n = total (iterate A w k) n + total A (n+k) := by
  induction k generalizing n with
  | zero =>
    rw [iterate.eq_2,total_step hw,total_zero,total_zero,Nat.add_zero,add_zero,zero_add]
  | succ k ih =>
    rw [iterate.eq_2,total_step hw,ih,iterate.eq_2,total_step hw,
        show n+1+k=n+(k+1) by omega,add_assoc]

theorem root_triangle {w : Field2} (hw : Routing w) (A : Field2) (n : Nat) :
    iterate A w (n+1) [] [] = triangle A n := by
  change total (iterate A w (n+1)) 0 = _
  induction n with
  | zero => rw [tri_zero,increment hw,total_zero,zero_add,Nat.zero_add]
  | succ n ih => rw [tri_step,increment hw,ih,Nat.zero_add]

theorem dominate {A w : Field2} (hw : Routing w) (nn : ∀ a b, 0 ≤ A a b) (k m : Nat) :
    total (iterate A w k) m ≤ total (iterate A w (k+m)) 0 := by
  induction m generalizing k with
  | zero => exact le_rfl
  | succ m ih =>
    rw [show k + (m+1) = k+1+m by omega]
    refine le_trans ?_ (ih (k+1))
    rw [iterate.eq_2,total_step hw]
    exact le_add_of_nonneg_left (layer_nonneg (E_nonneg nn) _)

theorem root_bound {w A : Field2} {K : ℝ} (hw : Routing w) (nn : ∀ a b, 0 ≤ A a b)
    (h : ∀ n, triangle A n ≤ K) (k : Nat) : iterate A w k [] [] ≤ K := by
  exact (iterate_inc nn hw k [] []).trans ((root_triangle hw A k).le.trans (h k))

theorem point_bound {w A : Field2} {K : ℝ} (hw : Routing w) (nn : ∀ a b, 0 ≤ A a b)
    (h : ∀ n, triangle A n ≤ K) (a b) :
    BddAbove (range fun k => iterate A w k a b) := by
  refine ⟨2^(a.length+b.length) * K,?_⟩
  rintro _ ⟨k,rfl⟩
  refine (point_pair (iterate_nn nn hw k) a b).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (dominate hw nn _ _).trans (root_bound hw nn h _)

theorem root_sup {w A : Field2} {K : ℝ} (hw : Routing w) (nn : ∀ a b, 0 ≤ A a b)
    (h : ∀ n, triangle A n ≤ K) : IsLUB (range (triangle A)) (least A w [] []) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    rw [← root_triangle hw]
    exact le_csSup (point_bound hw nn h _ _) (mem_range_self _)
  · intro y hy
    exact csSup_le (range_nonempty _) (by
      rintro _ ⟨k,rfl⟩
      exact root_bound hw nn (fun n => hy (mem_range_self n)) k)

theorem plan_of_eq {A w H : Field2} (hw : Routing w) (n : ∀ a b, 0 ≤ H a b)
    (e : ∀ a b, H a b = step A w H a b) : Plan A (first w H) (second w H) (H [] []) := by
  refine ⟨?_,fun j => (drain hw j).le,?_⟩
  · intro a b; rw [split_flow]; exact n a b
  · intro a b; rw [split_flow]; exact (e a b).symm.le

theorem plan_iff (A : Field2) (nn : ∀ a b, 0 ≤ A a b) (K : ℝ) :
    (∃ L R, Plan A L R K) ↔ ∀ n, triangle A n ≤ K := by
  constructor
  · rintro ⟨_,_,h⟩; exact payment h
  · intro h
    have bd := point_bound admissible nn h
    have z := plan_of_eq admissible (least_nn bd) (equation nn admissible bd)
    have le : least A priority [] [] ≤ K :=
      (root_sup admissible nn h).2 (by rintro _ ⟨i,rfl⟩;exact h i)
    exact ⟨_,_,z.1,fun n => (z.2.1 n).trans le,z.2.2⟩

/-- At fixed source the optimal signed budget is its triangular mass.
Every routing attains the optimum with a nonnegative split. -/
theorem optimum (A : Field2) (nn : ∀ a b, 0 ≤ A a b) (K : ℝ)
    (h : ∀ n, triangle A n ≤ K) :
    ∃ v : ℝ, IsLUB (range (triangle A)) v ∧ v ≤ K ∧
      (∀ B : ℝ, (∃ L R, Plan A L R B) ↔ v ≤ B) ∧
      ∀ w : Field2, Routing w → ∃ H : Field2,
        (∀ a b, 0 ≤ H a b) ∧ (∀ a b, H a b = step A w H a b) ∧
        H [] [] = v ∧ Plan A (first w H) (second w H) v ∧
        ∀ G : Field2, (∀ a b, 0 ≤ G a b) →
          (∀ a b, step A w G a b ≤ G a b) → ∀ a b, H a b ≤ G a b := by
  have lub := root_sup admissible nn h
  refine ⟨_,lub,lub.2 (by rintro _ ⟨i,rfl⟩;exact h i),?_,?_⟩
  · intro B
    rw [plan_iff A nn B]
    constructor
    · exact fun hb => lub.2 (by rintro _ ⟨i,rfl⟩;exact hb i)
    · exact fun le n => (lub.1 (mem_range_self n)).trans le
  · intro w hw
    have bd := point_bound hw nn h
    have eq := equation nn hw bd
    have z := plan_of_eq hw (least_nn bd) eq
    rw [root hw admissible A] at z
    exact ⟨_,least_nn bd,eq,root hw admissible A,z,fun _ a b => minimal hw a b⟩

#print axioms plan_iff
#print axioms optimum
end
end Grid91.Dual
