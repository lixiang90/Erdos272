module

public import Erdos272.Capacity.N20258.VariablePrice20258

@[expose] public section
namespace JSP233.IntervalWindow
open StarCompletion APGeometry APClasses88404 APClassFrame88404 ResidueCapacity20258
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def Long (F : Finset (Finset ℤ)) := ∃ I∈F, 2200≤I.card ∧ ∃ l r, I=Finset.Icc l r

/-- For each possible length j there are at most j intervals through
the common point. This argument needs no choice of a longest member. -/
theorem triangle {N : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground N) F)
    (short : ¬Long F) : (StepAP F 1).card ≤ 2421100 := by
  rcases (StepAP F 1).eq_empty_or_nonempty with empty|ne
  · simp [empty]
  obtain ⟨c,_,root⟩ := common_root law ne
  let C (j : ℕ) := (Finset.range j).image (fun i : ℕ => Finset.Icc (c-(i:ℤ)) (c-i+j-1))
  obtain ⟨m,lim⟩ : ∃ m : ℕ, m=2201 := ⟨_,rfl⟩
  have cover : StepAP F 1⊆(Finset.range m).biUnion C := by
    intro S hs
    obtain ⟨p,step⟩ := ap_at hs
    obtain ⟨_,l,r,h⟩ := step
    have eq : S=Finset.Icc l r := by ext z; simp [h]
    have bounds := Finset.mem_Icc.mp (show c∈Finset.Icc l r from eq ▸ root S hs)
    have small : S.card<2200 := lt_of_not_ge (fun big => short ⟨S,subset F 1 hs,big,l,r,eq⟩)
    have size : S.card=(r+1-l).toNat := by rw [eq,Int.card_Icc]
    refine Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨(c-l).toNat,Finset.mem_range.mpr (by omega),?_⟩⟩
    apply Eq.trans _ eq.symm
    congr 1 <;> omega
  apply ((Finset.card_le_card cover).trans Finset.card_biUnion_le).trans
  have each (i : ℕ) (_ : i∈Finset.range m) : (C i).card ≤ i :=
    Finset.card_image_le.trans_eq (Finset.card_range i)
  apply (Finset.sum_le_sum each).trans
  rw [Finset.sum_range_id,lim]

private def quad (d : ℕ) : ℚ := if d=1 then 0 else 1/(4*(d:ℚ)^2)
private def lin (d : ℕ) : ℚ := 1/(d:ℚ)

set_option maxRecDepth 20000 in
private theorem coeff :
    (∑ d∈steps,quad d)≤(112321/1000000:ℚ) ∧ (∑ d∈steps,lin d)≤(2714/1000:ℚ) := by
  decide +kernel

theorem selected {N : ℕ} {F : Finset (Finset ℤ)} (pos : 1≤N)
    (law : Legal (Ground N) F) (short : ¬Long F) :
    let n : ℝ := ((N-1:ℕ):ℝ)
    (∑ d∈steps,((StepAP F d).card:ℝ))≤2421100+112321/1000000*n^2+2714/1000*n := by
  dsimp only
  let n : ℝ := ((N-1:ℕ):ℝ)
  have nonneg : 0≤n := Nat.cast_nonneg _
  have point (d : ℕ) (hd : d∈steps) :
      ((StepAP F d).card:ℝ)≤ (if d=1 then (2421100:ℝ) else 0)+(quad d:ℝ)*n^2+(lin d:ℝ)*n := by
    by_cases one : d=1
    · subst d
      have := triangle law short
      have b : ((StepAP F 1).card:ℝ)≤2421100 := by exact_mod_cast this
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
end JSP233.IntervalWindow
