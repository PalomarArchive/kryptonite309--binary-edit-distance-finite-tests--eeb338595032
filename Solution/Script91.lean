module
public import Solution.Reverse91

/- A formal bridge from optimal alignments to arbitrary sequences of
   single-letter edits. No restriction is put on intermediate lengths
   or on the order in which a script chooses its editing positions. -/

@[expose] public section
namespace BinaryInput
set_option autoImplicit false

/-- One unit-cost edit at any position. The prefix and suffix are unrestricted. -/
inductive Single : Bits → Bits → Prop where
  | erase (u v : Bits) (a : Bool) : Single (u ++ a::v) (u ++ v)
  | insert (u v : Bits) (a : Bool) : Single (u ++ v) (u ++ a::v)
  | change (u v : Bits) (a b : Bool) : a ≠ b → Single (u ++ a::v) (u ++ b::v)

/-- A sequence of exactly k edits, with no monotonicity condition on positions. -/
inductive Script : Bits → Bits → Nat → Prop where
  | stop (x : Bits) : Script x x 0
  | step {x y z : Bits} {k : Nat} : Single x y → Script y z k → Script x z (k+1)

private theorem toScript {x y : Bits} {r : ℕ} (h : Align x y r) (u : Bits) :
    Script (u ++ x) (u ++ y) r := by
  induction h generalizing u with
  | empty => exact .stop _
  | @delete x y k a _ ih =>
    exact .step (.erase u x a) (ih u)
  | @insert x y k a _ ih =>
    apply Script.step (.insert u x a)
    simpa only [List.append_assoc,List.singleton_append] using ih (u ++ [a])
  | @diag x y k a b _ ih =>
    by_cases eq : a = b
    · subst a
      simpa only [List.append_assoc,List.singleton_append,ite_true,Nat.add_zero]
        using ih (u ++ [b])
    · rw [ite_eq_right eq]
      apply Script.step (.change u x a b eq)
      simpa only [List.append_assoc,List.singleton_append] using ih (u ++ [b])

private theorem addLetter {x y : Bits} {k : Nat} (h : Align x y k)
    (u v : Bits) (a : Bool) (e : x = u ++ v) :
    edit (u ++ a::v) y ≤ k+1 := by
  induction h generalizing u with
  | empty =>
    cases u with
    | nil =>
      simp only [List.nil_append] at e ⊢
      subst v
      exact minimal (.delete a .empty)
    | cons => simp at e
  | @delete x y k c h ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at e ⊢
      subst v
      exact minimal (.delete a (.delete c h))
    | cons d u =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact le_trans (minimal (.delete d (minimum _ _))) (Nat.add_le_add_right (ih u e.2) 1)
  | insert d _ ih =>
    exact le_trans (minimal (.insert d (minimum _ _))) (Nat.add_le_add_right (ih u e) 1)
  | @diag x y k c d h ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at e ⊢
      subst v
      exact minimal (.delete a (.diag c d h))
    | cons f u =>
      simp only [List.cons_append,List.cons.injEq] at e
      have := ih u e.2
      rw [List.cons_append,← e.1]
      exact le_trans (minimal (.diag c d (minimum _ _))) (by omega)

private theorem dropLetter {x y : Bits} {k : Nat} (h : Align x y k)
    (u v : Bits) (a : Bool) (e : x = u ++ a::v) :
    edit (u ++ v) y ≤ k+1 := by
  induction h generalizing u with
  | empty => cases u <;> simp at e
  | @delete x y k c h ih =>
    cases u with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      obtain ⟨_,rfl⟩ := e
      exact le_trans (minimal h) (by omega)
    | cons d u =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact le_trans (minimal (.delete d (minimum _ _))) (Nat.add_le_add_right (ih u e.2) 1)
  | insert d _ ih =>
    exact le_trans (minimal (.insert d (minimum _ _))) (Nat.add_le_add_right (ih u e) 1)
  | @diag x y k c d h ih =>
    cases u with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      obtain ⟨_,rfl⟩ := e
      exact le_trans (minimal (.insert d h)) (by omega)
    | cons f u =>
      simp only [List.cons_append,List.cons.injEq] at e
      have := ih u e.2
      rw [List.cons_append,← e.1]
      exact le_trans (minimal (.diag c d (minimum _ _))) (by omega)

private theorem singleBound {x y : Bits} (s : Single x y) (z : Bits) :
    edit x z ≤ edit y z + 1 := by
  cases s with
  | erase u v a => exact addLetter (minimum _ _) u v a rfl
  | insert u v a => exact dropLetter (minimum _ _) u v a rfl
  | change u v a b _ => exact Grid91.Dual.change_cost (minimum _ _) u v b a rfl

private theorem scriptBound {x y : Bits} {k : Nat} (s : Script x y k) :
    edit x y ≤ k := by
  induction s with
  | stop x => exact minimal (Grid91.diagonal x)
  | step h _ ih => exact le_trans (singleBound h _) (Nat.add_le_add_right ih 1)

/-- Minimum alignment cost equals the least number of unrestricted single edits. -/
theorem script_minimum (x y : Bits) : IsLeast {k | Script x y k} (edit x y) :=
  ⟨toScript (minimum x y) [],fun _ h => scriptBound h⟩

end BinaryInput
