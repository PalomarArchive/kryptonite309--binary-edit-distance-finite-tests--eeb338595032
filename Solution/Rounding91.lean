module
public import Solution.Confidence91

/- Small witnesses for inequalities with millions of factors. The only
   executable operations here are natural additions, products and divisions. -/
@[expose] public section
namespace Grid91.Dual.Bounds
noncomputable section
set_option autoImplicit false

def scale : Nat := 2^128
theorem scale_pos : 0 < scale := by decide
theorem bp : (0:ℝ) < scale := by exact_mod_cast scale_pos

def up (a b : Nat) := (a+b-1)/b
def sqr (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 =>
    let p := sqr a n
    up (p*p) scale

def capQ (a b n : Nat) : Nat := sqr (up (a*scale) b) n

theorem up_mul (a b : Nat) (p : 0 < b) : a ≤ up a b * b := by
  unfold up
  have v := Nat.mod_lt (a+b-1) p
  have w := Nat.mod_add_div (a+b-1) b
  rw [Nat.mul_comm b] at w
  omega

theorem capQ_le (a b : Nat) (hb : 0 < b) (n : Nat) :
    ((a:ℝ)/b)^(2^n) ≤ (capQ a b n:ℝ)/scale := by
  have hp := bp
  induction n with
  | zero =>
    rw [pow_zero,pow_one,div_le_div_iff₀ (by positivity) hp]
    exact_mod_cast up_mul (a*scale) b hb
  | succ n ih =>
    rw [pow_succ,pow_mul]
    refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
    rw [div_pow,pow_two ((capQ a b n):ℝ),pow_two (scale:ℝ),div_le_div_iff₀
      (by positivity) hp,← mul_assoc (capQ a b (n+1):ℝ)]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast up_mul (capQ a b n*capQ a b n) scale scale_pos) hp.le

theorem enough_bits (s n : Nat) (hs : 0 < s)
    (test : (2^n+1)*(s+1)^4*capQ (base s-1) (base s) n ≤ s^4*scale) :
    (2^n+1)*(s+1)^4*(2*s*(s+1)-1)^(2^n) ≤ s^4*(2*s*(s+1))^(2^n) := by
  have hb : 0 < base s := by unfold base;positivity
  refine (integer_test hs).mpr ?_
  have l := capQ_le (base s-1) (base s) hb n
  refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ ((↑(2^n : Nat)):ℝ)+1)).trans ?_
  have p := bp
  rw [← mul_div_assoc,cap,div_pow,div_le_div_iff₀ p (by positivity),
      mul_right_comm ((↑(2^n : Nat):ℝ)+1)]
  exact_mod_cast test

theorem combined (a b d e i j y : Nat) (hb : 0 < b) (he : 0 < e) (hy : 0 < y)
    (test : 2*capQ a b i*capQ (d^3) (e^3) j*y < scale^2) :
    2*((a:ℝ)/b)^(2^i)*((d:ℝ)/e)^(3*2^j) < 1/y := by
  have h := bp
  have l := capQ_le a b hb i
  have r := capQ_le (d^3) (e^3) (by positivity) j
  rw [Nat.cast_pow,Nat.cast_pow,← div_pow,← pow_mul] at r
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
    r (by positivity) (by positivity)) ?_
  rw [← mul_div_assoc (2:ℝ),div_mul_div_comm,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,← pow_two]
  exact_mod_cast test

#print axioms enough_bits
#print axioms combined
end
end Grid91.Dual.Bounds
