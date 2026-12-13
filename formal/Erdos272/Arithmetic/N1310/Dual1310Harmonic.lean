module

public import Erdos272.Arithmetic.HarmonicSharp39

@[expose] public section
namespace JSP233.Dual1310Harmonic
open HarmonicAbel29
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 12000

def prefixSum : ℕ → ℕ
  | 0 => 0
  | d+1 => prefixSum d + (10000000+d)/(d+1)

/-- Round each reciprocal upwards once, with a common denominator. -/
private theorem sound (n : ℕ) : 10000000*Harmonic n≤(prefixSum n:ℝ) := by
  induction n with
  | zero => simp [Harmonic,prefixSum]
  | succ d ih =>
    have h : 10000000≤((10000000+d)/(d+1))*(d+1) := by
      have := Nat.div_add_mod (10000000+d) (d+1)
      have := Nat.mod_lt (10000000+d) (show 0<d+1 by omega)
      rw [Nat.mul_comm]
      omega
    have hr : (10000000:ℝ)≤(((10000000+d)/(d+1):ℕ):ℝ)*((d+1:ℕ):ℝ) := by exact_mod_cast h
    rw [prefixSum,Nat.cast_add,Harmonic,Finset.sum_Icc_succ_top (by omega : 1≤d+1),mul_add]
    apply add_le_add ih
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact hr

theorem bound {n : ℕ} (k p : ℕ) (nk : n≤k) (ok : prefixSum k≤10000*p) :
    Harmonic n≤(p:ℝ)/1000 := by
  have v : (prefixSum k:ℝ)≤10000*p := by exact_mod_cast ok
  linarith only [harmonic_mono nk,sound k,v]

theorem tangent : Harmonic 1023≤751/100 := by
  have h := bound 1023 7510 le_rfl (by decide +kernel)
  norm_num at h ⊢
  exact h

#print axioms bound
end JSP233.Dual1310Harmonic
