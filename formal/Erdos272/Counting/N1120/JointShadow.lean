module

public import Erdos272.Capacity.N88404.SevenShadow88404
public import Erdos272.Arithmetic.N1310.Dual1310Harmonic
public import Erdos272.Counting.N1120.JointPool

@[expose] public section
namespace JSP233.JointShadow
open StarCompletion HarmonicAbel29 IntrinsicTriples208 SieveConstants88404
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

theorem harmonic {N : ℕ} (hi : N < 1160) : Harmonic N ≤ 765/100 := by
  have tangent := RootHeight20258.harmonic_tangent N 1024 (by decide)
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at tangent
  linarith only [tangent,Dual1310Harmonic.tangent,show (N:ℝ)≤1159 by exact_mod_cast (show N≤1159 by omega)]

/-- The same seven-stride estimate works at every multiplier 1/(kN) with k ≥ 3. -/
theorem actual {N : ℕ} {F : Finset (Finset ℤ)} {k : ℝ}
    (lo : 1000 ≤ N) (hi : N < 1160) (hk : 3 ≤ k) (legal : Legal (Ground N) F) :
    ((F.filter IsAP).card : ℝ)+6*(1/(k*(N : ℝ)))*(∑ S ∈ F, ((Pool S).card : ℝ)) ≤
      (129/800+(Alpha 1/k+k^2/(432*(Alpha 1)^2)))*(N : ℝ)^2+(765/100+(3-(299/100)*Alpha 1)/k)*N := by
  let n : ℝ := N
  let g := 1/(k*n)
  have hn : (1 : ℝ) ≤ n := by
    change (1 : ℝ) ≤ (N : ℝ)
    exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : 0 < n := by linarith
  have hk0 : 0 < k := by linarith
  have hg : 0 < g := by dsimp [g]; positivity
  have scale : k*g*n=1 := by dsimp [g]; field_simp
  have cap : 3*g*(n-1) ≤ 1 := by
    nlinarith only [scale,hg.le,mul_nonneg (sub_nonneg.mpr hk) (mul_nonneg hg.le hn0.le)]
  have J := SevenShadow88404.actual_joint lo hg cap legal
  have harm := harmonic hi
  have nlo : 1000≤n := by dsimp only [n]; exact_mod_cast lo
  have hcube : (n-1)^3≤n^3-(299/100)*n^2 := by
    nlinarith only [nlo,mul_le_mul_of_nonneg_right nlo hn0.le]
  have halpha := (alpha_range (by simp [Steps] : 1 ∈ Steps)).1
  have cubic := mul_le_mul_of_nonneg_left hcube (mul_nonneg halpha.le hg.le)
  have linear := mul_le_mul_of_nonneg_left harm hn0.le
  have eqn : (129/800+3*g)*n^2+n*(765/100)+Alpha 1*g*(n^3-(299/100)*n^2)+1/(432*(Alpha 1*g)^2) =
      (129/800+(Alpha 1/k+k^2/(432*(Alpha 1)^2)))*n^2+(765/100+(3-(299/100)*Alpha 1)/k)*n := by
    dsimp only [g]
    field_simp [hk0.ne',hn0.ne',halpha.ne']
    ring
  change _+6*g*_ ≤ (129/800+3*g)*n^2+n*Harmonic N+Alpha 1*g*(n-1)^3+1/(432*(Alpha 1*g)^2) at J
  linarith only [J,cubic,linear,eqn]

theorem five {N : ℕ} {F : Finset (Finset ℤ)}
    (lo : 1000 ≤ N) (hi : N < 1160) (legal : Legal (Ground N) F) :
    ((F.filter IsAP).card : ℝ)+6*(1/(5*(N : ℝ)))*(∑ S ∈ F, ((Pool S).card : ℝ)) ≤
      (129/800+250001/1000000)*(N : ℝ)^2+(776/100)*N := by
  have h := actual lo hi (by norm_num : (3:ℝ)≤5) legal
  rw [alpha_one] at h
  linarith only [h,sq_nonneg (N:ℝ),Nat.cast_nonneg (α:=ℝ) N]

#print axioms five
end
end JSP233.JointShadow
