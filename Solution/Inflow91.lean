module
public import Solution.Fixed91

/- Boundary terms can have either sign. Only their cumulative expected
   sum must be bounded above, uniformly in the cut. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput
noncomputable section
set_option autoImplicit false

theorem flow_estimate {A L R : Field2}
    (ha : ∀ a b, 0 ≤ A a b) (hp : ∀ a b, 0 ≤ L a b + R a b)
    (step : ∀ a b, A a b + (L (false::a) b+L (true::a) b)/2 +
        (R a (false::b)+R a (true::b))/2 ≤ L a b + R a b) (i j) :
    E A i j ≤ inflow L R (i+j+1) := by
  let H : Field2 := fun a b => L a b + R a b
  have eh : E H = fun i j => E L i j + E R i j := by
    funext i j; exact E_add L R i j
  have drift (a b) : E A a b + E L (a+1) b + E R a (b+1) ≤ E L a b + E R a b := by
    have h : E (fun x y => A x y + (L (false::x) y+L (true::x) y)/2 +
        (R x (false::y)+R x (true::y))/2) a b ≤ E (fun x y => L x y + R x y) a b :=
      avg_mono a fun x _ => avg_mono b fun y _ => step x y
    rw [E_add,E_add,E_add] at h
    simpa only [E,avg,avg_mid] using h
  have move (n) : total A n + total H (n+1) ≤
      total H n + (E L 0 (n+1) + E R (n+1) 0) := by
    have h := layer_mono drift n
    rw [layer_add,layer_add,layer_add] at h
    unfold total
    rw [eh,layer_add,layer_add,layer.eq_2,layer_right (E R)]
    linarith only [h]
  have running (n) : total H n ≤ inflow L R n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [inflow_succ]
      exact (le_add_of_nonneg_left (layer_nonneg (E_nonneg ha) n)).trans
        ((move n).trans (add_le_add ih le_rfl))
  rw [inflow_succ]
  have nonneg : 0 ≤ total H (i+j+1) := layer_nonneg (E_nonneg hp) _
  exact (entry (E_nonneg ha) i j).trans ((le_add_of_nonneg_right nonneg).trans
    ((move _).trans (add_le_add (running _) le_rfl)))

theorem sufficient {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 1)
    (cert : Feasible x t) {p q : Nat} (hq : 0 < q) (hit : 1 < x^(2*q)*t^p) :
    (p:ℝ)/q < Edit91.C91 := by
  obtain ⟨f,L,R,K,hf,hu,hp,hK,st⟩ := cert
  have kn : 0 ≤ K := (hp [] []).trans (hK 0)
  let A : Field2 := fun a b => mass x t a b * f a * f b
  have nn (a b) : 0 ≤ A a b :=
    mul_nonneg (mul_nonneg (by unfold mass;positivity) (hf a)) (hf b)
  have ub (n) : E A n n ≤ K := (flow_estimate nn hp st n n).trans (hK _)
  apply Grid91.strict hx.le ht ht' kn _ hq hit
  apply squeeze f hx.le ht.le hf hu nn ub
  intro n a b ha hb
  simp only [A,mass,ha,hb,two_mul]
  exact le_rfl

theorem drain {w H : Field2} (hw : Routing w) (n : Nat) :
    inflow (first w H) (second w H) n = H [] [] := by
  induction n with
  | zero => exact split_flow w H [] []
  | succ n ih =>
    have l : E (first w H) 0 (n+1) = 0 := by
      change avg (n+1) (first w H []) = 0
      rw [avg]
      simp [first,hw.2.1 _ (List.cons_ne_nil _ _),avg_const]
    have r : E (second w H) (n+1) 0 = 0 := by
      change avg (n+1) (fun a => second w H a []) = 0
      rw [avg]
      simp [second,hw.2.2 _ (List.cons_ne_nil _ _),avg_const]
    rw [inflow_succ,ih,l,r,zero_add,add_zero]

theorem realize {w H : Field2} {x t : ℝ} (hw : Routing w) (nn : ∀ a b, 0 ≤ H a b)
    (eq : ∀ a b, H a b = step (mass x t) w H a b) : Feasible x t := by
  refine ⟨fun _ => 1,first w H,second w H,H [] [],fun _ => zero_le_one,
    fun n => by rw [mult_const,one_pow],?_,fun n => (drain hw n).le,?_⟩
  · intro a b;rw [split_flow];exact nn a b
  · intro a b
    rw [split_flow,mul_one,mul_one]
    exact (eq a b).symm.le

#print axioms sufficient
#print axioms realize
end
end Grid91.Dual
