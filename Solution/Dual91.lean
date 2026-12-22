module
public import Solution.Inflow91

/- Two exact criteria for a strict rational lower bound. Neither requires
   the potentials to have finite memory. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91
noncomputable section
set_option autoImplicit false

def priority : Field2 := fun a _ => if a = [] then 0 else 1

theorem admissible : Routing priority := by
  refine ⟨fun a _ => ?_,fun _ _ => by simp [priority],fun a ha => by simp [priority,ha]⟩
  unfold priority
  split <;> norm_num

theorem Universal.feasible {x t} (v : Universal x t) : Feasible x t := by
  obtain ⟨_,_,h⟩ := v
  obtain ⟨H,nn,eq,_,_⟩ := h priority admissible
  exact realize admissible nn eq

theorem necessary {p q : Nat} (hq : 0 < q) (gap : (p:ℝ)/q < C91) :
    ∃ x t : ℝ, 0 < x ∧ 0 < t ∧ t ≤ 1 ∧ 1 < x^(2*q)*t^p ∧ Universal x t := by
  obtain ⟨x,t,r,hx,ht,ht',rp,hr,hit,b⟩ := prices hq gap
  have h := rectangle_decay hx ht ht' rp b
  have nn (a b) : 0 ≤ mass x t a b := by unfold mass;positivity
  have bound (w) (hw : Routing w) := finite nn hw rp hr h
  refine ⟨x,t,hx,ht,ht',hit,least (mass x t) priority [] [],
      least_nn (bound priority admissible) [] [],?_⟩
  intro w hw
  exact ⟨least (mass x t) w,least_nn (bound w hw),equation nn hw (bound w hw),
    root hw admissible _,fun _ gn sg => minimal hw gn sg⟩

/-- Exact criterion by nonnegative potentials for all routings. -/
theorem routing_iff (p q : Nat) (hq : 0 < q) :
    (p:ℝ)/q < C91 ↔
      ∃ x t : ℝ, 0 < x ∧ 0 < t ∧ t ≤ 1 ∧ 1 < x^(2*q)*t^p ∧ Universal x t := by
  refine ⟨necessary hq,?_⟩
  rintro ⟨x,t,hx,ht,ht',hit,u⟩
  exact sufficient hx ht ht' u.feasible hq hit

/-- Exact criterion by a pair of signed potentials, with optional reweighting. -/
theorem signed_iff (p q : Nat) (hq : 0 < q) :
    (p:ℝ)/q < C91 ↔
      ∃ x t : ℝ, 0 < x ∧ 0 < t ∧ t ≤ 1 ∧ 1 < x^(2*q)*t^p ∧ Feasible x t := by
  constructor
  · intro gap
    obtain ⟨x,t,hx,ht,ht',hit,u⟩ := necessary hq gap
    exact ⟨x,t,hx,ht,ht',hit,u.feasible⟩
  · rintro ⟨x,t,hx,ht,ht',hit,cert⟩
    exact sufficient hx ht ht' cert hq hit

#print axioms routing_iff
#print axioms signed_iff
end
end Grid91.Dual
