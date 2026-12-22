module
public import Solution.Size91

/- The integer tests have witnesses at every prescribed precision. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91
noncomputable section
set_option autoImplicit false

theorem length_exists (s : Nat) (hs : 0 < s) (N : Nat) :
    ∃ k : Nat, N < k ∧ (k+1)*(s+1)^4*(2*s*(s+1)-1)^k ≤ s^4*(2*s*(s+1))^k := by
  obtain ⟨rp,hr⟩ := ratio_bounds hs
  have cp : 0 < cap s := by unfold cap;positivity
  by_contra! bad
  have large (k : Nat) (hk : N < k) : cap s < (k+1:ℝ)*(ratio s)^k :=
    lt_of_not_ge fun test => not_le_of_gt (bad k hk) ((integer_test hs).mpr test)
  have b (j : Nat) :
      (j:ℝ)*cap s+budget (ratio s) (N+1+j) ≤ budget (ratio s) (N+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have u := cycle hr (N+1+j)
      have v := large (N+1+j) (by omega)
      rw [← Nat.add_assoc,Nat.cast_succ]
      linarith only [ih,u,v]
  obtain ⟨m,hm⟩ := exists_nat_gt (budget (ratio s) (N+1)/cap s)
  have pos : 0 ≤ budget (ratio s) (N+1+m) := by
    have d := sub_pos.mpr hr
    unfold budget
    positivity
  linarith only [(div_lt_iff₀ cp).mp hm,b m,pos]

theorem finite_iff (p q : Nat) (hq : 0 < q) :
    (p:ℝ)/q < C91 ↔ ∃ s k : Nat, 0 < s ∧ 0 < k ∧
      (k+1)*(s+1)^4*(2*s*(s+1)-1)^k ≤ s^4*(2*s*(s+1))^k ∧
      (p*s+q)*k*2^(2*k) < sumDistances k*(q*s) := by
  constructor
  · intro gap
    obtain ⟨u,hu⟩ := exists_nat_one_div_lt (sub_pos.mpr gap)
    obtain ⟨k,hk,b⟩ := length_exists (u+1) (by omega) 0
    refine ⟨u+1,k,by omega,hk,b,narrow hq (by omega) hk ?_⟩
    push_cast
    linarith only [hu,per_length hk]
  · rintro ⟨s,k,hs,hk,b,h⟩
    have z := (normalize hk (Nat.mul_pos hq hs)).mpr h
    push_cast at z
    have e : ((p:ℝ)*s+q)/(q*s) = (p:ℝ)/q+1/s := by field_simp
    rw [e] at z
    linarith only [z,(error_bound s k hs hk b).2]

theorem rational_tilt {s : Nat} (hs : 0 < s) :
    ∃ u v : Nat, 0 < u ∧ u ≤ v ∧ tilt s ^ (2*s) = (u:ℝ)/v := by
  let n := s*(s+1)
  have n2 : 2 ≤ n := Nat.mul_le_mul hs (show 2 ≤ s+1 by omega)
  refine ⟨(n-1)^(2*s),n^(2*s),by exact pow_pos (by omega) _,
    Nat.pow_le_pow_left (by omega) _,?_⟩
  have nn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.cast_pow,Nat.cast_pow,← div_pow,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have id : (n:ℝ)=(s:ℝ)*(s+1) := by unfold n;push_cast;rfl
  have d : tilt s = ((n:ℝ)-1)/n := by
    rw [tilt,diff,← id]
    field_simp
  rw [d]

theorem moment_iff (p q : Nat) (hq : 0 < q) :
    (p:ℝ)/q < C91 ↔ ∃ k u v : Nat, 0 < k ∧ 0 < u ∧ u ≤ v ∧
      ((k+1:ℝ)^2 * E (fun a b => ((u:ℝ)/v)^edit a b) k k)^q <
        ((u:ℝ)/v)^(p*k+4*q) := by
  constructor
  · intro gap
    obtain ⟨s,k,hs,hk,b,h⟩ := (finite_iff p q hq).mp gap
    obtain ⟨ap,ar,cp,smooth,_⟩ := numbers hs
    obtain ⟨u,v,hu,hv,e⟩ := rational_tilt hs
    refine ⟨k,u,v,hk,hu,hv,?_⟩
    rw [← e]
    refine threshold hq hs hk ap ar cp smooth (enough hs b) ?_
    have z := (normalize hk (Nat.mul_pos hq hs)).mpr h
    push_cast at z
    exact lt_of_eq_of_lt (by field_simp) z
  · rintro ⟨k,u,v,hk,hu,hv,h⟩
    have v0 : 0 < v := by omega
    have le : (u:ℝ)/v ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hv)
    exact single hq hk (by positivity) le h

#print axioms length_exists
#print axioms finite_iff
#print axioms moment_iff
end
end Grid91.Dual
