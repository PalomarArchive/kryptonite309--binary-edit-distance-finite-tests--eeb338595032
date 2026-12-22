module
public import Solution.Engine91
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Unit-cost edit distance of independent uniform binary strings

At length $n$ every ordered pair of words has weight $2^{-2n}$. We count only
insertions, deletions and substitutions. The first claim identifies the limit,
and the second gives a strict lower bound for that same number.
-/
@[expose] public section
open Filter Set Topology

namespace BinaryInput

/-- Alignments of cost exactly $r$. A diagonal matches two equal letters
for free or substitutes one unequal letter for one unit. -/
inductive Align : Bits → Bits → Nat → Prop where
  | empty : Align [] [] 0
  | delete {x y : Bits} {r : Nat} (b : Bool) : Align x y r → Align (b::x) y (r+1)
  | insert {x y : Bits} {r : Nat} (b : Bool) : Align x y r → Align x (b::y) (r+1)
  | diag {x y : Bits} {r : Nat} (a b : Bool) :
      Align x y r → Align (a::x) (b::y) (r + if a=b then 0 else 1)

/-- Minimum cost over all alignments. A deletion of all letters followed by
insertion of the target word always gives an alignment. -/
noncomputable def edit (x y : Bits) : ℕ := sInf {r | Align x y r}

/-- The Cartesian square of the length-$n$ words, with order and diagonal retained. -/
def pairs (n : ℕ) := (cube n).flatMap fun x => (cube n).map fun y => (x,y)

/-- Sum of the unit edit distances of all ordered pairs. -/
noncomputable def sumDistances (n : ℕ) := ((pairs n).map fun r => edit r.1 r.2).sum
end BinaryInput

namespace Edit91
noncomputable section

/-- Expected distance under the product of two uniform distributions. -/
def mean (n : ℕ) : ℝ := (BinaryInput.sumDistances n : ℝ) / 2^(2*n)

/-- Mean distance per letter. Its value at zero does not affect the limit. -/
def rate (n : ℕ) : ℝ := mean n / n

/-- Infimum over positive lengths, identified with the limit by `converges`. -/
def C91 : ℝ := sInf (rate '' Ioi 0)

end
end Edit91

namespace Grid91
open BinaryInput
noncomputable section
abbrev Field2 := Bits → Bits → ℝ

def avg : ℕ → (Bits → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg n (fun x => (f (false::x) + f (true::x))/2)

def E (f : Field2) (i j : ℕ) := avg i fun x => avg j (f x)

def mult (n : ℕ) (f : Bits → ℝ) := ((cube n).map f).prod

namespace Dual
def mass (x t : ℝ) (a b : Bits) : ℝ := x^(a.length+b.length)*t^edit a b

/-- Expected boundary inflow up to total length n, including the root. -/
def inflow (L R : Field2) : Nat → ℝ
  := Nat.rec (motive := fun _ => ℝ) (L [] [] + R [] [])
    (fun n sum => sum + (E L 0 (n+1) + E R (n+1) 0))

/-- Signed certificate with a product-one change of weight at every length.
Only the sum of the two potentials must be nonnegative. -/
def Feasible (x t : ℝ) : Prop :=
  ∃ (f : Bits → ℝ) (L R : Field2) (K : ℝ),
    (∀ a, 0 ≤ f a) ∧ (∀ n, mult n f = 1) ∧
    (∀ a b, 0 ≤ L a b + R a b) ∧ (∀ n, inflow L R n ≤ K) ∧
    ∀ a b, mass x t a b * f a * f b + (L (false::a) b + L (true::a) b)/2 +
      (R a (false::b) + R a (true::b))/2 ≤ L a b + R a b

theorem inflow_succ (L R : Field2) (n) :
    inflow L R (n+1) = inflow L R n + (E L 0 (n+1) + E R (n+1) 0) := rfl

/-- Fraction sent to the predecessor that deletes the first letter of the
first word. On an axis there is only one available predecessor. -/
def Routing (w : Field2) : Prop :=
  (∀ a b, 0 ≤ w a b ∧ w a b ≤ 1) ∧
  (∀ b, b ≠ [] → w [] b = 0) ∧ (∀ a, a ≠ [] → w a [] = 1)

/-- First-coordinate flow. -/
def first (w H : Field2) : Field2 := fun a b => w a b * H a b
/-- Second-coordinate flow. -/
def second (w H : Field2) : Field2 := fun a b => (1-w a b) * H a b
/-- One backward step with nonnegative source term A. -/
def step (A w H : Field2) : Field2 := fun a b =>
  A a b + (first w H (false::a) b + first w H (true::a) b)/2 +
    (second w H a (false::b) + second w H a (true::b))/2

/-- For every admissible routing there is a nonnegative exact solution
which is least among all nonnegative supersolutions for that routing.
The root value is the same for all routings. -/
def Universal (x t : ℝ) : Prop :=
  ∃ v : ℝ, 0 ≤ v ∧ ∀ w : Field2, Routing w → ∃ H : Field2,
    (∀ a b, 0 ≤ H a b) ∧ (∀ a b, H a b = step (mass x t) w H a b) ∧
    H [] [] = v ∧ ∀ G : Field2, (∀ a b, 0 ≤ G a b) →
      (∀ a b, step (mass x t) w G a b ≤ G a b) → ∀ a b, H a b ≤ G a b

/-- Expected source mass in the triangle of total lengths at most n. -/
def triangle (A : Field2) (n : Nat) : ℝ :=
  ((List.range (n+1)).map fun m =>
    ((List.range (m+1)).map fun i => E A i (m-i)).sum).sum

/-- A signed pair with cumulative expected boundary inflow at most K. -/
def Plan (A L R : Field2) (K : ℝ) : Prop :=
  (∀ a b, 0 ≤ L a b + R a b) ∧ (∀ n, inflow L R n ≤ K) ∧
    ∀ a b, A a b + (L (false::a) b + L (true::a) b)/2 +
      (R a (false::b) + R a (true::b))/2 ≤ L a b + R a b

/-- Expected value of f of the total distance of m independent pairs
of length-k uniform binary words. Each pair uses two fresh words. -/
def ensemble (k : Nat) : Nat → (Nat → ℝ) → ℝ
  | 0, f => f 0
  | m+1, f => E (fun a b => ensemble k m (fun z => f (edit a b + z))) k k

end Dual
end
end Grid91
