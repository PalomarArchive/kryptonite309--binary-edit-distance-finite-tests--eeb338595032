module
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Finite tests and potential criteria for the binary edit-distance constant

The strings are independent and uniformly distributed at each fixed length.
The potential criteria allow dependence on the entire pair of words.
The finite tests concern a single length and do not assert completeness of
any finite window. The probability statements are for an independent
uniform draw. The last two claims use a width-four witness.
-/

@[expose] public section
open Filter Set Topology
namespace BinaryInput

/-- A finite binary string. -/
abbrev Bits := List Bool

/-- An alignment with integer cost. Each gap costs one, a match costs
zero, and a substitution costs one. -/
inductive Align : Bits → Bits → Nat → Prop where
  | empty : Align [] [] 0
  | delete {x y : Bits} {r : Nat} (b : Bool) : Align x y r → Align (b::x) y (r+1)
  | insert {x y : Bits} {r : Nat} (b : Bool) : Align x y r → Align x (b::y) (r+1)
  | diag {x y : Bits} {r : Nat} (a b : Bool) :
      Align x y r → Align (a::x) (b::y) (r + if a=b then 0 else 1)

/-- Minimum cost over alignments. Deleting and reinserting always suffices. -/
noncomputable def edit (x y : Bits) : ℕ := sInf {r | Align x y r}

/-- One unit-cost edit at any position. The prefix and suffix are unrestricted. -/
inductive Single : Bits → Bits → Prop where
  | erase (u v : Bits) (a : Bool) : Single (u ++ a::v) (u ++ v)
  | insert (u v : Bits) (a : Bool) : Single (u ++ v) (u ++ a::v)
  | change (u v : Bits) (a b : Bool) : a ≠ b → Single (u ++ a::v) (u ++ b::v)

/-- A sequence of exactly k edits, with no monotonicity condition on positions. -/
inductive Script : Bits → Bits → Nat → Prop where
  | stop (x : Bits) : Script x x 0
  | step {x y z : Bits} {k : Nat} : Single x y → Script y z k → Script x z (k+1)

/-- Minimum alignment cost is exactly the least possible length of an edit script. -/
theorem script_minimum (x y : Bits) : IsLeast {k | Script x y k} (edit x y) := by
  sorry

/-- Each word of length n appears once, partitioned by the leading bit. -/
def cube : ℕ → List Bits
  | 0 => [[]]
  | n+1 => ((cube n).map (false :: ·)) ++ ((cube n).map (true :: ·))

/-- All ordered pairs of length-n words, including identical words. -/
def pairs (n : ℕ) := (cube n).flatMap fun x => (cube n).map fun y => (x,y)

/-- Total distance over the ordered pairs. -/
noncomputable def sumDistances (n : ℕ) := ((pairs n).map fun r => edit r.1 r.2).sum

/-- The enumeration visits every length-n word exactly once and counts ordered pairs. -/
theorem uniform (n : ℕ) :
    (cube n).Nodup ∧ (∀ x, x ∈ cube n ↔ x.length = n) ∧ (pairs n).length = 2^(2*n) := by
  sorry
end BinaryInput

noncomputable section
open BinaryInput

namespace Edit91
/-- Mean edit distance for independent uniform words of length n. -/
def mean (n : ℕ) : ℝ := (sumDistances n : ℝ) / 2^(2*n)

/-- Mean distance per letter, used only at positive lengths. -/
def rate (n : ℕ) : ℝ := mean n / n

/-- Infimum of the rates over positive lengths. -/
def C91 : ℝ := sInf (rate '' Ioi 0)

/-- The infimum is the asymptotic rate. -/
theorem converges : Tendsto rate atTop (𝓝 C91) := by
  sorry
end Edit91

namespace Grid91
/-- A real function of any two finite words, including unequal lengths. -/
abbrev Field2 := Bits → Bits → ℝ

/-- Uniform average over words of length n, by conditioning on one bit. -/
def avg : ℕ → (Bits → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg n (fun x => (f (false::x) + f (true::x))/2)

/-- Mean over independent words of lengths i and j. -/
def E (f : Field2) (i j : ℕ) := avg i fun x => avg j (f x)

/-- Product over all length-n words. -/
def mult (n : ℕ) (f : Bits → ℝ) := ((cube n).map f).prod

namespace Dual
/-- Local source with a length factor and a discount for edit cost. -/
def mass (x t : ℝ) (a b : Bits) : ℝ := x^(a.length+b.length)*t^edit a b

/-- Total expected inflow on the two axes through length n, counting
both components at the empty pair. -/
def inflow (L R : Field2) : Nat → ℝ
  := Nat.rec (motive := fun _ => ℝ) (L [] [] + R [] [])
    (fun n sum => sum + (E L 0 (n+1) + E R (n+1) 0))

/-- Signed potentials with nonnegative sum, one product-normalized weight
per word, a uniform upper bound on inflow, and a local inequality. -/
def Feasible (x t : ℝ) : Prop :=
  ∃ (f : Bits → ℝ) (L R : Field2) (K : ℝ),
    (∀ a, 0 ≤ f a) ∧ (∀ n, mult n f = 1) ∧
    (∀ a b, 0 ≤ L a b + R a b) ∧ (∀ n, inflow L R n ≤ K) ∧
    ∀ a b, mass x t a b * f a * f b + (L (false::a) b + L (true::a) b)/2 +
      (R a (false::b) + R a (true::b))/2 ≤ L a b + R a b

/-- Fraction sent to the predecessor that shortens the first word.
A vertex on an axis has just one predecessor, except at the empty pair. -/
def Routing (w : Field2) : Prop :=
  (∀ a b, 0 ≤ w a b ∧ w a b ≤ 1) ∧
  (∀ b, b ≠ [] → w [] b = 0) ∧ (∀ a, a ≠ [] → w a [] = 1)

/-- Portion of a nonnegative potential sent along the first coordinate. -/
def first (w H : Field2) : Field2 := fun a b => w a b * H a b

/-- Portion sent along the second coordinate. -/
def second (w H : Field2) : Field2 := fun a b => (1-w a b) * H a b

/-- Source A plus incoming flow from all one-letter extensions.
Each new bit has probability one half. -/
def step (A w H : Field2) : Field2 := fun a b =>
  A a b + (first w H (false::a) b + first w H (true::a) b)/2 +
    (second w H a (false::b) + second w H a (true::b))/2

/-- For every routing there is an exact nonnegative solution that is least
among nonnegative supersolutions. All these least solutions share a root value. -/
def Universal (x t : ℝ) : Prop :=
  ∃ v : ℝ, 0 ≤ v ∧ ∀ w : Field2, Routing w → ∃ H : Field2,
    (∀ a b, 0 ≤ H a b) ∧ (∀ a b, H a b = step (mass x t) w H a b) ∧
    H [] [] = v ∧ ∀ G : Field2, (∀ a b, 0 ≤ G a b) →
      (∀ a b, step (mass x t) w G a b ≤ G a b) → ∀ a b, H a b ≤ G a b

/-- A strict rational lower bound holds exactly when price parameters
can be chosen before the routing and work for every routing. -/
theorem routing_iff (p q : Nat) (hq : 0 < q) :
    (p:ℝ)/q < Edit91.C91 ↔
      ∃ x t : ℝ, 0 < x ∧ 0 < t ∧ t ≤ 1 ∧ 1 < x^(2*q)*t^p ∧ Universal x t := by
  sorry

/-- A second exact criterion using signed potentials. -/
theorem signed_iff (p q : Nat) (hq : 0 < q) :
    (p:ℝ)/q < Edit91.C91 ↔
      ∃ x t : ℝ, 0 < x ∧ 0 < t ∧ t ≤ 1 ∧ 1 < x^(2*q)*t^p ∧ Feasible x t := by
  sorry

/-- Sum of source expectations over all pairs of lengths with sum at most n. -/
def triangle (A : Field2) (n : Nat) : ℝ :=
  ((List.range (n+1)).map fun m =>
    ((List.range (m+1)).map fun i => E A i (m-i)).sum).sum

/-- A signed pair covering an arbitrary source A, with budget K. -/
def Plan (A L R : Field2) (K : ℝ) : Prop :=
  (∀ a b, 0 ≤ L a b + R a b) ∧ (∀ n, inflow L R n ≤ K) ∧
    ∀ a b, A a b + (L (false::a) b + L (true::a) b)/2 +
      (R a (false::b) + R a (true::b))/2 ≤ L a b + R a b

/-- A nonnegative source admits a signed pair of budget K precisely when
each triangular sum is at most K. -/
theorem plan_iff (A : Field2) (nn : ∀ a b, 0 ≤ A a b) (K : ℝ) :
    (∃ L R, Plan A L R K) ↔ ∀ n, triangle A n ≤ K := by
  sorry

/-- The least budget is the supremum of the triangular sums.
Every routing realizes that budget via a least nonnegative solution. -/
theorem optimum (A : Field2) (nn : ∀ a b, 0 ≤ A a b) (K : ℝ)
    (h : ∀ n, triangle A n ≤ K) :
    ∃ v : ℝ, IsLUB (range (triangle A)) v ∧ v ≤ K ∧
      (∀ B : ℝ, (∃ L R, Plan A L R B) ↔ v ≤ B) ∧
      ∀ w : Field2, Routing w → ∃ H : Field2,
        (∀ a b, 0 ≤ H a b) ∧ (∀ a b, H a b = step A w H a b) ∧
        H [] [] = v ∧ Plan A (first w H) (second w H) v ∧
        ∀ G : Field2, (∀ a b, 0 ≤ G a b) →
          (∀ a b, step A w G a b ≤ G a b) → ∀ a b, H a b ≤ G a b := by
  sorry

open Edit91

/-- An integer test on s and k that bounds the error of the mean per letter
at a single positive length k by the reciprocal of s. -/
theorem error_bound (s k : Nat) (hs : 0 < s) (hk : 0 < k)
    (check : (k+1)*(s+1)^4*(2*s*(s+1)-1)^k ≤ s^4*(2*s*(s+1))^k) :
    0 ≤ rate k - C91 ∧ rate k - C91 ≤ 1/(s:ℝ) := by
  sorry

/-- At every positive integral precision parameter s, the size test
succeeds for arbitrarily large lengths. -/
theorem length_exists (s : Nat) (hs : 0 < s) (N : Nat) :
    ∃ k : Nat, N < k ∧ (k+1)*(s+1)^4*(2*s*(s+1)-1)^k ≤ s^4*(2*s*(s+1))^k := by
  sorry

/-- A strict rational lower bound admits a finite certificate using only
the total distance at one length and integer arithmetic. -/
theorem finite_iff (p q : Nat) (hq : 0 < q) :
    (p:ℝ)/q < C91 ↔ ∃ s k : Nat, 0 < s ∧ 0 < k ∧
      (k+1)*(s+1)^4*(2*s*(s+1)-1)^k ≤ s^4*(2*s*(s+1))^k ∧
      (p*s+q)*k*2^(2*k) < sumDistances k*(q*s) := by
  sorry

/-- An alternative finite certificate uses just one rational value of
the probability generating function at a single positive length. -/
theorem moment_iff (p q : Nat) (hq : 0 < q) :
    (p:ℝ)/q < C91 ↔ ∃ k u v : Nat, 0 < k ∧ 0 < u ∧ u ≤ v ∧
      ((k+1:ℝ)^2 * E (fun a b => ((u:ℝ)/v)^edit a b) k k)^q <
        ((u:ℝ)/v)^(p*k+4*q) := by
  sorry
/-- Expected value of f of the total distance of m independent pairs
of length-k uniform binary words. Each pair uses two fresh words. -/
def ensemble (k : Nat) : Nat → (Nat → ℝ) → ℝ
  | 0, f => f 0
  | m+1, f => E (fun a b => ensemble k m (fun z => f (edit a b + z))) k k

/-- Two-sided probability of failing to cover the limiting mean.
The interval has a one-sided bias correction and two sampling tails. -/
theorem confidence (s k m u : Nat) (hs : 0 < s) (hk : 0 < k) (hm : 0 < m)
    (size : (k+1)*(s+1)^4*(2*s*(s+1)-1)^k ≤ s^4*(2*s*(s+1))^k)
    (t c : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (cp : 0 < c) (hc : (1+t)^2 ≤ 4*t*c^2) :
    ensemble k m (fun z => if ((z:ℝ)-u)/(k*m)-1/s ≤ C91 ∧ C91 ≤ ((z:ℝ)+u)/(k*m)
      then 0 else 1) ≤ 2*c^(2*k*m)*t^u := by
  sorry

/-- Under the uniform product law for eight independent pairs of length
4194304, the probability that this interval misses the limiting constant
is strictly below one in thirty million. The probability concerns the
rule, not any particular realization. -/
theorem design :
    ensemble 4194304 8 (fun z => if ((z:ℝ)-24576)/(4194304*8)-1/370 ≤ C91 ∧
      C91 ≤ ((z:ℝ)+24576)/(4194304*8) then 0 else 1) < 1/30000000 := by
  sorry

end Dual
end Grid91

namespace Edit91
/-- A particular feasible pair of rational parameters for the signed criterion. -/
theorem witness : Grid91.Dual.Feasible
    (((108946200391151:Nat):ℝ)/((100000000000000:Nat):ℝ))
    (((53794443759467:Nat):ℝ)/((100000000000000:Nat):ℝ)) := by
  sorry

/-- A numerical application, with no finite checks left as hypotheses. -/
theorem strict : (691 : ℝ) / 2500 < C91 := by
  sorry
end Edit91
end
