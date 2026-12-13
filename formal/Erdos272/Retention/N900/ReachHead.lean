module

public import Erdos272.Retention.N1700.FocalHead

@[expose] public section
namespace JSP233.ReachHead
open StarCompletion APGeometry APCount41 HarmonicAbel29 DenseDeletion40
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open FocalExterior (Spec extra)
def TripleRoot (F : Finset (Finset ℤ)) (c : ℕ) : Prop :=
  ∃ T∈F, IsAP T ∧ 3∣Step T ∧ (c:ℤ)∈T

/-- One rooted multiple of three fixes the residue of every progression of step three. -/
theorem aligned {F : Finset (Finset ℤ)} {S : Finset ℤ} {N c : ℕ}
    (law : Legal (Ground N) F) (through : TripleRoot F c) (mem : S∈F) (ap : IsAP S)
    (step : Step S=3) (miss : (c:ℤ)∉S) (edge : (c:ℤ)≤High S) : (c:ℤ)≤Low S := by
  obtain ⟨T,ht,atT,d4,ct⟩ := through
  have ne : S≠T := by rintro rfl; contradiction
  obtain ⟨x,hx⟩ := isAP_nonempty (law.2 S mem T ht ne)
  obtain ⟨m,n⟩ := Finset.mem_inter.mp hx
  obtain ⟨_,_,s⟩ := actual_step ap
  obtain ⟨_,_,t⟩ := actual_step atT
  rw [step,Nat.cast_ofNat] at s
  have a := apAt_dvd_sub s (low_spec (isAP_nonempty ap)).1 m
  have b : (3:ℤ)∣(c:ℤ)-x := dvd_trans (by exact_mod_cast d4 : (3:ℤ)∣(Step T:ℤ)) (apAt_dvd_sub t n ct)
  by_contra! h
  apply miss
  exact apAt_fill s (low_spec (isAP_nonempty ap)).1 (high_spec (isAP_nonempty ap)).1 h.le edge (by omega)

theorem head (m : ℕ) (z : ℝ) (spec : Spec m z) {N L R : ℕ} {U : Finset (Finset ℤ)}
    {k j : ℕ} (kl : k≤L) (need : k=0 ∨ 2≤m)
    (shift : ∀ S∈U, Step S=2 → (k:ℤ)≤Low S)
    (jl : j≤L) (need3 : j=0 ∨ 3≤m)
    (third : ∀ S∈U, Step S=3 → (j:ℤ)≤Low S)
    (rn : R ≤ N) (legal : Legal (Ground N) U)
    (ap : ∀ S ∈ U, IsAP S) (steps : ∀ S ∈ U, Step S ∈ Finset.Icc 2 m)
    (ends : ∀ S ∈ U, Low S ≤ (L : ℤ) ∧ (R : ℤ) ≤ High S) :
    (U.card : ℝ) + k*((N:ℝ)-R)/4 + j*((N:ℝ)-R)/9 ≤ z*L*((N : ℝ)-R)+((L : ℝ)+(N-R))+2+extra m ((L:ℝ)+(N-R)) := by
  let b : ℝ := (N : ℝ)-R
  let w : ℝ := (L : ℝ)+b
  have b0 : 0 ≤ b := sub_nonneg.mpr (by exact_mod_cast rn)
  have maps : Set.MapsTo Step (↑U : Set (Finset ℤ)) (Finset.Icc 2 m) := steps
  have part : (U.card : ℝ) = ∑ d ∈ Finset.Icc 2 m, ((U.filter (fun S => Step S=d)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise maps
  have each (d : ℕ) : ((U.filter (fun S => Step S=d)).card : ℝ) +
      (if d=2 then k*b/4 else 0) + (if d=3 then j*b/9 else 0) ≤
      (L : ℝ)*b/(d : ℝ)^2+w/d+1 := by
    let V := U.filter (fun S => Step S=d)
    have sub : V ⊆ U := Finset.filter_subset _ _
    have legalV : Legal (Ground N) V :=
      ⟨fun S hS => legal.1 S (sub hS),fun S hS T hT => legal.2 S (sub hS) T (sub hT)⟩
    by_cases two : d=2
    · subst d
      have h := CoverParity.width (d:=2) rn legalV (fun S hs => isAP_nonempty (ap S (sub hs))) (by
        intro S hs
        obtain ⟨_,p,hp⟩ := actual_step (ap S (sub hs))
        exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using hp⟩) kl
        (fun S hs => shift S (sub hs) (Finset.mem_filter.mp hs).2) (fun S hs => ends S (sub hs))
      rw [ite_eq_left rfl,ite_eq_right (by decide : ¬(2:ℕ)=3),add_zero]
      change (V.card:ℝ)+_≤_
      dsimp only [w,b]
      norm_num at h ⊢
      linarith only [h]
    rw [ite_eq_right two,add_zero]
    by_cases three : d=3
    · subst d
      have h := CoverParity.width (d:=3) rn legalV (fun S hs => isAP_nonempty (ap S (sub hs))) (by
        intro S hs
        obtain ⟨_,p,hp⟩ := actual_step (ap S (sub hs))
        exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using hp⟩) jl
        (fun S hs => third S (sub hs) (Finset.mem_filter.mp hs).2) (fun S hs => ends S (sub hs))
      rw [ite_eq_left rfl]
      change (V.card:ℝ)+_≤_
      dsimp only [w,b]
      norm_num at h ⊢
      linarith only [h]
    rw [ite_eq_right three,add_zero]
    apply ActualExterior208.actual_same_step_endpoint_width rn legalV
      (fun S hS => isAP_nonempty (ap S (sub hS)))
    · intro S hS
      obtain ⟨_,p,hp⟩ := actual_step (ap S (sub hS))
      exact ⟨p, by simpa only [(Finset.mem_filter.mp hS).2] using hp⟩
    · exact fun S hS => ends S (sub hS)
  have coeff : (∑ d ∈ Finset.Icc (2 : ℕ) m, (1 : ℝ)/(d : ℝ)) ≤ (if m=11 then 203/100 else if m=6 then 29/20 else if m=4 then 13/12 else 1) ∧ (Finset.Icc 2 m : Finset ℕ).card≤(if m=11 then 10 else if m=6 then 5 else if m=4 then 3 else 2) := by
    rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num
    · norm_num
    · rw [show Finset.Icc 2 3 = ({2,3} : Finset ℕ) by decide]
      norm_num
    · rw [show Finset.Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
      norm_num
    · rw [show Finset.Icc 2 6 = ({2,3,4,5,6} : Finset ℕ) by decide]
      norm_num
    · rw [show Finset.Icc 2 11 = ({2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
      norm_num
  obtain ⟨lin,count⟩ := coeff
  have quad := spec.sum.le
  have sum := Finset.sum_le_sum (s := Finset.Icc 2 m) (fun d _ => each d)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_add_distrib,Finset.sum_ite_eq',←part] at sum
  have lhs : (if 2∈Finset.Icc 2 m then k*b/4 else 0)=k*b/4 := by
    rcases need with rfl|le
    · simp
    · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl,le⟩)]
  have rhs : (if 3∈Finset.Icc 2 m then j*b/9 else 0)=j*b/9 := by
    rcases need3 with rfl|le
    · simp
    · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨by decide,le⟩)]
  rw [lhs,rhs] at sum
  simp only [div_eq_mul_inv,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,mul_one] at sum
  simp only [one_div] at quad lin
  have q := mul_le_mul_of_nonneg_left quad (mul_nonneg (Nat.cast_nonneg (α := ℝ) L) b0)
  have e := mul_le_mul_of_nonneg_left lin (show 0 ≤ w by dsimp [w]; positivity)
  change (U.card:ℝ)+k*b/4+j*b/9 ≤ z*(L : ℝ)*b+w+2+extra m w
  have card : ((Finset.Icc 2 m).card:ℝ)≤(if m=11 then 10 else if m=6 then 5 else if m=4 then 3 else 2) := by
    split_ifs at count ⊢ <;> exact_mod_cast count
  unfold extra
  split_ifs at e card ⊢ <;> linarith only [sum,q,e,card]


#print axioms head
end
end JSP233.ReachHead
