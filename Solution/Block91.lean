module
public import Solution.Split91

/- A first cut bounds the full partition function by an average of
   products. Different possible cutting positions need not be disjoint. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91
noncomputable section
set_option autoImplicit false

theorem on_sizes {F G : Field2} {i j : Nat}
    (h : ∀ a b : Bits, a.length=i → b.length=j → F a b ≤ G a b) :
    E F i j ≤ E G i j :=
  avg_mono i fun a ha => avg_mono j fun b hb => h a b ha hb

theorem E_scale (F : Field2) (r : ℝ) (i j : Nat) :
    E (fun a b => r * F a b) i j = r * E F i j := by
  simp only [E,scaled_avg]

theorem E_layer (F : Nat → Nat → Field2) (k i j : Nat) :
    E (fun a b => layer (fun u v => F u v a b) k) i j =
      layer (fun u v => E (F u v) i j) k := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [layer.eq_2,E_add]
    rw [ih (fun u v => F (u+1) v)]

theorem slice_pair (F : Field2) (i j u v : Nat) :
    E (slice F u v) (u+i) (v+j) ≤ E F u v * E F i j := by
  unfold E
  rw [avg_cat,← avg_right]
  apply avg_mono u
  intro a ha
  rw [← scaled_avg]
  apply avg_mono i
  intro c _
  rw [avg_cat,← avg_right]
  apply avg_mono v
  intro b hb
  rw [← scaled_avg]
  refine avg_mono j fun d _ => ?_
  rw [← ha,← hb,joined]

theorem slice_ub {F : Field2} (nf : ∀ a b, 0 ≤ F a b)
    (i j u v : Nat) {M : ℝ} (nm : 0 ≤ M)
    (ih : u ≤ i → v ≤ j → E F (i-u) (j-v) ≤ M) :
    E (slice F u v) i j ≤ E F u v * M := by
  by_cases h : u ≤ i ∧ v ≤ j
  · have l := slice_pair F (i-u) (j-v) u v
    rw [Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2] at l
    exact l.trans (mul_le_mul_of_nonneg_left (ih h.1 h.2) (E_nonneg nf u v))
  · have z : E (slice F u v) i j ≤ E (fun _ _ => 0) i j := by
      exact on_sizes fun a b ha hb => by simp [slice,ha,hb,h]
    simp only [E,avg_const] at z
    exact z.trans (mul_nonneg (E_nonneg nf u v) nm)

theorem layer_smul (F : Plane) (M : ℝ) (k : Nat) :
    layer (fun i j => F i j * M) k = layer F k * M := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [layer,layer.eq_2 F,add_mul,ih (fun i j => F (i+1) j)]

theorem on_layer {F G : Plane} (k : Nat)
    (h : ∀ i j, i+j=k → F i j ≤ G i j) : layer F k ≤ layer G k := by
  induction k generalizing F G with
  | zero => exact h 0 0 rfl
  | succ k ih =>
    rw [layer,layer]
    exact add_le_add (h _ _ (by omega)) (ih fun i j hij => h (i+1) j (by omega))

theorem block {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 1)
    {k : Nat} (hk : 0 < k) (test : total (mass x t) k ≤ t^2) (i j : Nat) :
    E (mass x t) i j ≤ (1+x)^k := by
  let F := mass x t
  have nf (a b) : 0 ≤ F a b := by unfold F mass;positivity
  suffices claim : ∀ m i j : Nat, i+j=m → E F i j ≤ (1+x)^k from claim _ i j rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v eq
    by_cases short : m < k
    · have p : E F u v ≤ E (fun _ _ => (1+x)^k) u v := by
        apply on_sizes
        intro a b ha hb
        unfold F mass
        rw [ha,hb,eq]
        exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht')).trans
          ((pow_le_pow_left₀ hx.le (show x ≤ 1+x by linarith) m).trans
            (pow_le_pow_right₀ (show 1 ≤ 1+x by linarith) short.le))
      simpa only [E,avg_const] using p
    have q : E (fun a b => t^2*F a b) u v ≤
        E (fun a b => layer (fun l r => slice F l r a b) k) u v :=
      on_sizes fun a b ha hb => cut_weight hx ht ht' a b k (by omega)
    rw [E_scale,E_layer (slice F)] at q
    apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
    refine q.trans (le_trans ?_ (mul_le_mul_of_nonneg_right test (by positivity : 0 ≤ (1+x)^k)))
    unfold total
    rw [← layer_smul]
    refine on_layer k fun a b e => slice_ub nf u v a b (by positivity) ?_
    intro ha hb
    exact ih _ (by omega) _ _ rfl

#print axioms block
end
end Grid91.Dual
