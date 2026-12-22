module
public import Solution.Block91

/- Testing one square suffices. Only finite edit distances and positive
   powers enter the inequality, even when the threshold is rational. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91
noncomputable section
set_option autoImplicit false

def moment (t : ℝ) (k : Nat) := E (fun a b => t^edit a b) k k

theorem moment_pos {t : ℝ} (ht : 0 < t) (k : Nat) : 0 < moment t k := by
  have a (f : Bits → ℝ) (h : ∀ u, 0 < f u) (n : Nat) : 0 < avg n f := by
    induction n generalizing f with
    | zero => exact h []
    | succ n ih => exact ih _ fun u => div_pos (add_pos (h _) (h _)) (by norm_num)
  exact a _ (fun u => a _ (fun v => pow_pos ht _) k) k

theorem one_square {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 1)
    (k : Nat) (test : x^(2*k)*((k+1:ℝ)^2*moment t k) ≤ t^4) :
    total (mass x t) k ≤ t^2 := by
  have pos : 0 < (k+1:ℝ) := by positivity
  have b : total (mass x t) k ≤ (k+1:ℝ)*(t^2/((k:ℝ)+1)) := by
    apply layer_le
    intro i j ij
    let f : Field2 := fun a b => t^edit a b
    have l : E (mass x t) i j ≤ x^k*E f i j := by
      rw [← E_scale]
      apply on_sizes
      intro a b ha hb
      simp only [mass,ha,hb,ij,f];exact le_rfl
    refine l.trans ((le_div_iff₀ pos).mpr ?_)
    have nn : 0 ≤ E f i j := E_nonneg (fun a b => by unfold f;positivity) _ _
    have sq : E f i j ^ 2 ≤ moment t k := by
      rw [← ij]
      exact rectangular i j ht ht'
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:Nat) ≠ 0 by decide)).mp ?_
    rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm k 2,← pow_mul]
    refine le_trans ?_ test
    exact (show x^(2*k)*(E f i j)^2*(k+1:ℝ)^2 ≤ _ from
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by positivity)) (by positivity)).trans_eq
        (by ring)
  exact b.trans_eq (by field_simp)

theorem with_block {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 1)
    {k p q : Nat} (hk : 0 < k) (test : total (mass x t) k ≤ t^2)
    (hq : 0 < q) (hit : 1 < x^(2*q)*t^p) : (p:ℝ)/q < C91 := by
  have nn (a b) : 0 ≤ mass x t a b := by unfold mass;positivity
  apply Grid91.strict hx.le ht ht' (show 0 ≤ (1+x)^k by positivity) _ hq hit
  refine squeeze (fun _ => 1) hx.le ht.le (fun _ => zero_le_one)
    (fun n => by rw [mult_const,one_pow]) nn (fun n => block hx ht ht' hk test n n) ?_
  intro n a b ha hb
  simp only [mass,ha,hb,two_mul,mul_one]
  exact le_rfl

theorem single {p q k : Nat} (hq : 0 < q) (hk : 0 < k)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h : ((k+1:ℝ)^2 * moment t k)^q < t^(p*k+4*q)) : (p:ℝ)/q < C91 := by
  let z := (k+1:ℝ)^2*moment t k
  have zm := moment_pos ht k
  have zp : 0 < z := by unfold z;positivity
  have lo : 1/t^(p*k) < t^(4*q)/z^q := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm,← pow_add]
    exact h
  obtain ⟨x,hx,left,right⟩ := exists_pow_btwn (n:=2*q*k) (by positivity) lo (by positivity)
  have hit : 1 < x^(2*q)*t^p := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (show k ≠ 0 by omega)).mp
    rw [one_pow,mul_pow,← pow_mul,← pow_mul]
    exact (div_lt_iff₀ (by positivity)).mp left
  have price : x^(2*k)*z ≤ t^4 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show q ≠ 0 by omega)).mp
    rw [mul_pow,← pow_mul,← pow_mul,show 2*k*q=2*q*k by ring]
    exact ((lt_div_iff₀ (by positivity)).mp right).le
  exact with_block hx ht ht' hk (one_square hx ht ht' k price) hq hit

#print axioms single
end
end Grid91.Dual
