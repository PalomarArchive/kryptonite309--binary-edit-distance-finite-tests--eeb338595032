module
public import Solution.Dual91
public import Solution.Finish91

/- Relate the finite, padded certificate to the unpadded signed criterion. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput
noncomputable section
set_option autoImplicit false

theorem boundary_geometric {L R : Field2} {K : ℝ} (nn : 0 ≤ K)
    (l : ∀ b, L [] b ≤ K*rho^b.length)
    (r : ∀ a, R a [] ≤ K*rho^a.length) (n : Nat) : inflow L R n ≤ 200*K := by
  have claim (i) : inflow L R i ≤ 200*K - 198*K*rho^i := by
    induction i with
    | zero =>
      have u := l []
      have v := r []
      rw [List.length_nil,pow_zero] at u v
      change L [] [] + R [] [] ≤ _
      rw [pow_zero]
      linarith only [u,v]
    | succ i ih =>
      have u : E L 0 (i+1) ≤ K*rho^(i+1) :=
        (avg_mono (i+1) (f:=L []) (g:=fun _ => K*rho^(i+1)) fun b hb =>
          by simpa only [hb] using l b).trans (avg_const _ _).le
      have v : E R (i+1) 0 ≤ K*rho^(i+1) :=
        (avg_mono (i+1) (f:=fun a => R a []) (g:=fun _ => K*rho^(i+1)) fun a ha =>
          by simpa only [ha] using r a).trans (avg_const _ _).le
      rw [inflow_succ]
      refine (add_le_add ih (add_le_add u v)).trans_eq ?_
      rw [pow_succ]
      unfold rho
      ring
  have h := rho_pos
  exact (claim n).trans (sub_le_self _ (by positivity))

theorem from_table {b : Book} (v : b.Valid) (p : b.Params) : Feasible b.x b.t := by
  refine ⟨b.F,b.L,b.R,200*((b.B:ℝ)*b.M),b.F_nn,v.unit,v.total p,
    boundary_geometric (by positivity) (v.side p) (v.side p),?_⟩
  intro a c
  have he : edit (b.word a) (b.word c) ≤ edit a c := by
    have h := edit_append a c (pad b.w) (pad b.w)
    have t := best (diagonal (pad b.w))
    unfold Book.word
    omega
  have w : mass b.x b.t a c * b.F a * b.F c ≤ b.mass a c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.ht.le p.ht' he)
        (pow_nonneg b.x_nn _)) (b.F_nn _)) (b.F_nn _)
  exact (add_le_add (add_le_add w le_rfl) le_rfl).trans (v.local_bound p _ _)

#print axioms from_table
end
end Grid91.Dual
