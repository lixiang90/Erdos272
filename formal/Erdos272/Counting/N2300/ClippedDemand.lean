module

public import Erdos272.Arithmetic.N2300.ClippedLoss

@[expose] public section
namespace JSP233.ClippedDemand
open StaircaseGeometry StaircaseCertificate StaircaseSupply StaircaseTailBridge29
open CoprimeDensity52 TotientRows208 ClippedLoss
open scoped Classical BigOperators
set_option autoImplicit false

/-- Filling out a column adds at most one primitive pair per new cell.
The first two columns require the exact length-four cutoff. -/
private theorem column {h i r : ℕ} (hr : 1≤r) (le : i≤h+1) :
    (i-(3-r))+(Row r h).card+(if r≤2 then 1 else 0) ≤ h+1+MixedSupply (i-1) r := by
  by_cases first : r=1
  · subst r
    have row : (Row 1 h).card=h := by simp [Row]
    have mix : MixedSupply (i-1) 1=(i-1)-1 := by
      unfold MixedSupply
      rw [show ((Finset.range (i-1+1)).filter (fun a => 0<a ∧ Nat.gcd a 1=1 ∧ a≠1))=
          Finset.Icc 2 (i-1) by
        ext a; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc,Nat.gcd_one_right, true_and, and_true];omega]
      rw [Nat.card_Icc]; omega
    rw [row,mix,if_pos (by decide : (1:ℕ)≤2)]
    omega
  let U := (Finset.range (i-1+1)).filter (fun a => 0<a ∧ Nat.gcd a r=1 ∧ a≠r)
  have sub : Row r h⊆U∪Finset.Ioc (i-1) h := by
    intro j hj
    obtain ⟨m,cop⟩ := Finset.mem_filter.mp hj
    have := Finset.mem_Icc.mp m
    by_cases big : i-1<j
    · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨big,by omega⟩)
    have rel := cop.symm.gcd_eq_one
    apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,rel,?_⟩
    rintro rfl
    rw [Nat.gcd_self] at rel
    omega
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ioc] at bound
  change (Row r h).card≤MixedSupply (i-1) r+(h-(i-1)) at bound
  split <;> omega

theorem rectangle {C : Finset (ℕ×ℕ)} (valid : ∀p∈C, Valid p)
    (left : 2≤Height C) (right : 2≤Width C) :
    C.card+phi (Height C)+phi (Width C)+(coprimeRectangle (Width C) (Height C)).card ≤
      (PrimitivePool (Family C)).card+Height C*Width C+Height C+Width C := by
  let h := Height C
  let b := Width C
  have cols := Finset.sum_le_sum (s:=Finset.Icc 1 b) (fun r hr =>
    column (Finset.mem_Icc.mp hr).1 (profile_height_bound C r))
  have corr : (∑ r∈Finset.Icc 1 b,if r≤2 then 1 else 0)=2 := by
    rw [←Finset.sum_filter,show (Finset.Icc 1 b).filter (fun r => r≤2)=Finset.Icc 1 2 by
      ext r; simp only [Finset.mem_filter,Finset.mem_Icc]; dsimp only [b];omega]
    decide
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,corr,Finset.sum_add_distrib,
    Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul] at cols
  have rows : (coprimeRectangle b h).card=∑ r∈Finset.Icc 1 b,(Row r h).card := by
    exact_mod_cast actual_rectangle_rows b h
  rw [←rows] at cols
  have demand := validDown_demand_mono valid
  rw [family_card,family_card,validDown_card_sum] at demand
  have split : Finset.range (b+1)=insert 0 (Finset.Icc 1 b) := by
    ext r; simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]; omega
  rw [split,Finset.sum_insert (by simp)] at demand
  have side := profile_height_bound C 0
  have actual := actual_pool_eq_totient C left right
  have eq : (PrimitivePool (Family C)).card+4=phi h+phi b+
      ∑ r∈Finset.Icc 1 b,MixedSupply (Profile C r-1) r := by
    have pay : ((PrimitivePool (Family C)).card:ℝ)+4=(phi h:ℝ)+phi b+
        ∑ r∈Finset.Icc 1 b,(MixedSupply (Profile C r-1) r:ℝ) := by
      simp only [phi,h,b,Nat.cast_sum]
      linarith only [actual]
    exact_mod_cast pay
  rw [Nat.mul_add, Nat.mul_one,Nat.mul_comm b (Height C)] at cols
  dsimp only [b,h] at *
  omega

#print axioms rectangle
end JSP233.ClippedDemand
