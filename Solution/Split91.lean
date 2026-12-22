module
public import Solution.Optimum91

/- A cut at one prescribed total length. A diagonal step can jump over
   the cut. Replacing that step by two gaps costs at most two. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput
noncomputable section
set_option autoImplicit false

theorem cut {a b : Bits} {r : Nat} (h : Align a b r)
    (k : Nat) (hk : k ≤ a.length+b.length) :
    ∃ A B C D : Bits, a=A++C ∧ b=B++D ∧ A.length+B.length=k ∧
      edit A B + edit C D ≤ r+2 := by
  induction h generalizing k with
  | empty =>
    have z := BinaryInput.minimal Align.empty
    exact ⟨[],[],[],[],rfl,rfl,by simpa using (Nat.eq_zero_of_le_zero hk).symm,by omega⟩
  | @delete a b r u h ih =>
    cases k with
    | zero =>
      have z := BinaryInput.minimal Align.empty
      have l := BinaryInput.minimal (Align.delete u h)
      exact ⟨[],[],_,_,rfl,rfl,rfl,by omega⟩
    | succ n =>
      obtain ⟨A,B,C,D,rfl,rfl,hl,hc⟩ := ih n (by simp only [List.length_cons] at hk;omega)
      have l := BinaryInput.minimal (Align.delete u (minimum A B))
      exact ⟨u::A,B,C,D,rfl,rfl,by simp only [List.length_cons];omega,by omega⟩
  | @insert a b r v h ih =>
    cases k with
    | zero =>
      have z := BinaryInput.minimal Align.empty
      have l := BinaryInput.minimal (Align.insert v h)
      exact ⟨[],[],_,_,rfl,rfl,rfl,by omega⟩
    | succ n =>
      obtain ⟨A,B,C,D,rfl,rfl,hl,hc⟩ := ih n (by simp only [List.length_cons] at hk;omega)
      have l := BinaryInput.minimal (Align.insert v (minimum A B))
      exact ⟨A,v::B,C,D,rfl,rfl,by simp only [List.length_cons];omega,by omega⟩
  | @diag a b r u v h ih =>
    match k with
    | 0 =>
      have z := BinaryInput.minimal Align.empty
      have l := BinaryInput.minimal (Align.diag u v h)
      exact ⟨[],[],_,_,rfl,rfl,rfl,by omega⟩
    | 1 =>
      have l := BinaryInput.minimal (Align.delete u Align.empty)
      have m := BinaryInput.minimal (Align.insert v h)
      exact ⟨[u],[],a,v::b,rfl,rfl,rfl,by omega⟩
    | n+2 =>
      obtain ⟨A,B,C,D,rfl,rfl,hl,hc⟩ := ih n (by simp only [List.length_cons] at hk;omega)
      have l := BinaryInput.minimal (Align.diag u v (minimum A B))
      exact ⟨u::A,v::B,C,D,rfl,rfl,by simp only [List.length_cons];omega,by omega⟩

/-- A term for a fixed split, set to zero for impossible indices. -/
def slice (F : Field2) (i j : Nat) : Field2 := fun a b =>
  if i ≤ a.length ∧ j ≤ b.length then
    F (a.take i) (b.take j) * F (a.drop i) (b.drop j)
  else 0

theorem slice_nn {F : Field2} (nf : ∀ a b, 0 ≤ F a b) (i j : Nat) (a b) :
    0 ≤ slice F i j a b := by
  unfold slice
  split
  · exact mul_nonneg (nf _ _) (nf _ _)
  · exact le_rfl

theorem joined (F : Field2) (a b c d : Bits) :
    slice F a.length b.length (a++c) (b++d) = F a b * F c d := by
  simp [slice]

theorem cut_weight {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 1)
    (a b : Bits) (k : Nat) (hk : k ≤ a.length+b.length) :
    t^2 * mass x t a b ≤ layer (fun i j => slice (mass x t) i j a b) k := by
  obtain ⟨A,B,C,D,rfl,rfl,rfl,dist⟩ := cut (minimum a b) k hk
  refine le_trans ?_ (entry (fun i j =>
    slice_nn (F:=mass x t) (fun u v => by unfold mass;positivity) i j (A++C) (B++D))
    A.length B.length)
  rw [joined]
  unfold mass
  rw [List.length_append,List.length_append,
    show A.length+C.length+(B.length+D.length) = (A.length+B.length)+(C.length+D.length)
      by omega,pow_add x]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' dist)
    (show 0 ≤ x^(A.length+B.length)*x^(C.length+D.length) by positivity)
  rw [pow_add t,pow_add t] at e
  linarith only [e]

#print axioms cut_weight
end
end Grid91.Dual
