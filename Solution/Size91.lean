module
public import Solution.Precision91

/- Choosing a = 1 - 1/(s(s+1)) makes the resulting error certificate
   an inequality between integers. -/
@[expose] public section
namespace Grid91.Dual
open BinaryInput Edit91
noncomputable section
set_option autoImplicit false

def diff (s : Nat) : ℝ := 1/((s:ℝ)*(s+1))
def tilt (s : Nat) : ℝ := 1-diff s
def cost (s : Nat) : ℝ := 1+diff s/2
def base (s : Nat) : Nat := 2*s*(s+1)
def ratio (s : Nat) : ℝ := ((base s-1:Nat):ℝ)/base s
def cap (s : Nat) : ℝ := ((s:ℝ)/(s+1))^4

theorem numbers {s : Nat} (hs : 0 < s) :
    0 < tilt s ∧ tilt s < 1 ∧ 0 < cost s ∧
    (1+(tilt s)^(2*s))^2 ≤ 4*(tilt s)^(2*s)*(cost s)^2 ∧
    cost s * tilt s ≤ ratio s ∧ cap s ≤ ((tilt s)^(2*s))^2 := by
  have dp : 0 < diff s := by unfold diff;positivity
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have dn : diff s < 1 := by
    unfold diff
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have ap : 0 < tilt s := sub_pos.mpr dn
  have ar : tilt s < 1 := sub_lt_self _ dp
  have cp : 0 < cost s := by unfold cost;positivity
  have v : (s:ℝ)^2*diff s = (s:ℝ)/(s+1) := by unfold diff;field_simp
  have l : (s:ℝ)/(s+1) ≤ tilt s ^ s := by
    refine le_trans (le_of_eq ?_) (bernoulli dp dn.le s)
    unfold diff
    field_simp
    ring
  have h := bernoulli dp dn.le s
  have u := pow_le_one₀ ap.le ar.le (n:=s)
  have sq : (1-tilt s^s)^2 ≤ (s*diff s)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr u) (by unfold tilt;linarith only [h]) _
  have e : (s*diff s)^2 ≤ diff s*tilt s^s := by
    rw [mul_pow,pow_two (diff s),← mul_assoc,v,mul_comm]
    exact mul_le_mul_of_nonneg_left l dp.le
  have lin : 1+(tilt s ^ s)^2 ≤ 2*(tilt s^s)*cost s := by
    unfold cost
    linarith only [sq.trans e]
  refine ⟨ap,ar,cp,?_,?_,?_⟩
  · rw [Nat.mul_comm 2 s,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) lin 2).trans_eq (by ring)
  · have sb : 1 ≤ base s := by unfold base;exact Nat.mul_pos (Nat.mul_pos (by decide) hs) (by omega)
    have r : ratio s = 1-diff s/2 := by
      rw [ratio,Nat.cast_sub sb]
      unfold base diff
      push_cast
      field_simp
    rw [r]
    unfold cost tilt
    nlinarith only [sq_nonneg (diff s)]
  · rw [Nat.mul_comm 2 s,pow_mul,← pow_mul (tilt s^s)]
    exact pow_le_pow_left₀ (by positivity) l 4

theorem ratio_bounds {s : Nat} (hs : 0 < s) : 0 < ratio s ∧ ratio s < 1 := by
  have h : 2 ≤ base s :=
    calc
      2 = 2*1*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) (by omega)
  have a : (0:ℝ) < base s := by exact_mod_cast (show 0 < base s by omega)
  rw [ratio,Nat.cast_sub (show 1 ≤ base s by omega),Nat.cast_one]
  have b : (2:ℝ) ≤ base s := by exact_mod_cast h
  exact ⟨div_pos (by linarith) a,(div_lt_iff₀ a).mpr (by linarith)⟩

theorem integer_test {s k : Nat} (hs : 0 < s) :
    (k+1)*(s+1)^4*(base s-1)^k ≤ s^4*(base s)^k ↔
      (k+1:ℝ)*(ratio s)^k ≤ cap s := by
  have h : 0 < (base s:ℝ) := by unfold base;positivity
  rw [ratio,cap,div_pow,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_right_comm (k+1:ℝ)]
  exact_mod_cast Iff.rfl

theorem enough {s k : Nat} (hs : 0 < s)
    (check : (k+1)*(s+1)^4*(base s-1)^k ≤ s^4*(base s)^k) :
    (k+1:ℝ)*(cost s*tilt s)^k ≤ ((tilt s)^(2*s))^2 := by
  obtain ⟨ap,_,cp,_,r,low⟩ := numbers hs
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos cp ap).le r k)
    (by positivity)).trans (((integer_test hs).mp check).trans low)

theorem error_bound (s k : Nat) (hs : 0 < s) (hk : 0 < k)
    (check : (k+1)*(s+1)^4*(2*s*(s+1)-1)^k ≤ s^4*(2*s*(s+1))^k) :
    0 ≤ rate k - C91 ∧ rate k - C91 ≤ 1/(s:ℝ) := by
  obtain ⟨ap,ar,cp,h,_⟩ := numbers hs
  exact precision hs hk ap ar cp h (enough hs check)

#print axioms error_bound
end
end Grid91.Dual
