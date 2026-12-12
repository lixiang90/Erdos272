module

public import Erdos272.Capacity.N20258.VariablePrice20258

@[expose] public section
namespace JSP233.CoverWindow
open StarCompletion APGeometry APClasses88404 APClassFrame88404 ResidueCapacity20258
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private def quad (d : ℕ) : ℚ := if d=1 then 0 else 1/(4*(d:ℚ)^2)
private def lin (d : ℕ) : ℚ := 1/(d:ℚ)

set_option maxRecDepth 20000 in
private theorem coeff :
    (∑ d∈steps,quad d)≤(112321/1000000:ℚ) ∧ (∑ d∈steps,lin d)≤(2714/1000:ℚ) := by
  decide +kernel

theorem selected {N : ℕ} {F : Finset (Finset ℤ)} (pos : 1≤N)
    (law : Legal (Ground N) F) :
    let n : ℝ := ((N-1:ℕ):ℝ)
    (∑ d∈steps,((StepAP F d).card:ℝ))≤(StepAP F 1).card+112321/1000000*n^2+2714/1000*n := by
  dsimp only
  let n : ℝ := ((N-1:ℕ):ℝ)
  have nonneg : 0≤n := Nat.cast_nonneg _
  have point (d : ℕ) (hd : d∈steps) :
      ((StepAP F d).card:ℝ)≤ (if d=1 then ((StepAP F 1).card:ℝ) else 0)+(quad d:ℝ)*n^2+(lin d:ℝ)*n := by
    by_cases one : d=1
    · subst d
      have b : ((StepAP F 1).card:ℝ)≤((StepAP F 1).card:ℝ) := le_rfl
      simp only [ite_true,quad,lin,Rat.cast_zero,zero_mul,add_zero]
      exact b.trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨f⟩ := frame_nonempty pos (positive hd) law
    obtain ⟨y,hy,hf,size,_⟩ := geometry f (positive hd)
    have dp : 0<(d:ℝ) := by exact_mod_cast positive hd
    have w : (f.size:ℝ)-1≤n/d := (le_div_iff₀ dp).mpr (by
      dsimp [n]; rw [Nat.cast_sub pos,Nat.cast_one,mul_comm]; exact f.span)
    have yb := pow_le_pow_left₀ (show 0≤2*y by positivity) (hf.trans w) 2
    simp only [quad,lin,ite_eq_right one,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,
      Rat.cast_pow,Rat.cast_natCast,zero_add]
    rw [show 1/(4*(d:ℝ)^2)*n^2=(n/d)^2/4 by ring,show 1/(d:ℝ)*n=n/d by ring]
    nlinarith only [size,w,yb]
  have sum := Finset.sum_le_sum point
  have unit : 1∈steps := by decide
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left unit,
    ←Finset.sum_mul,←Finset.sum_mul] at sum
  have a := (Rat.cast_le (K:=ℝ)).mpr coeff.1
  have b := (Rat.cast_le (K:=ℝ)).mpr coeff.2
  push_cast at a b
  exact sum.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right a (sq_nonneg n)))
    (mul_le_mul_of_nonneg_right b nonneg))

#print axioms selected
end
end JSP233.CoverWindow
