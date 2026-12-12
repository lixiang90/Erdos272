module

public import Erdos272.Counting.N7500.WeightSites

@[expose] public section
namespace JSP233.WeightWindow
open StarCompletion
open scoped Classical BigOperators
set_option autoImplicit false

/-- On a fixed denominator grid, the distance between its first and
last allowed numerators, multiplied by the anchor gap, is at most (N-1)q. -/
theorem spacing {x y : ℤ} {N a q l : ℕ} (xy : x<y) (div : q∣(y-x).toNat)
    (lo : 0<l) (left : l≤(y-x).toNat) (cap : N≤8000) :
    (Ground N ∩ grid x y a q).card≤1+7999*q/l := by
  let f (i:ℤ) := x+((y-x)*i)/q
  let I := (numerators a q).filter (fun i => f i ∈ Ground N)
  have sub : Ground N ∩ grid x y a q ⊆ I.image f := by
    intro z hz
    obtain ⟨ground,code⟩ := Finset.mem_inter.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp code
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,ground⟩,rfl⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  by_cases ne : I.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]; exact Nat.zero_le _
  have dvd : (q:ℤ)∣y-x := by
    rw [←Int.toNat_of_nonneg (by omega : 0≤y-x)]
    exact_mod_cast div
  have eq (i:ℤ) : (f i-x)*q=(y-x)*i := by
    dsimp only [f]
    rw [add_sub_cancel_left,Int.ediv_mul_cancel (dvd_mul_of_dvd_left dvd _)]
  let m := I.min' ne
  have small (i:ℤ) (hi : i∈I) : 1≤f i ∧ f i≤N :=
    (mem_ground N _).mp (Finset.mem_filter.mp hi).2
  have first := small m (Finset.min'_mem I ne)
  have inside : I⊆Finset.Icc m (m+↑(7999*q/l:ℕ)) := by
    intro i hi
    have le : m ≤ i := Finset.min'_le I i hi
    have da : (y-x)*(i-m)=(f i-f m)*q := by
      linear_combination (eq m)-(eq i)
    have up := small i hi
    have d0 := mul_le_mul_of_nonneg_right (by omega : (l:ℤ)≤y-x) (show 0 ≤ i-m by omega)
    have d1 := mul_le_mul_of_nonneg_right (by omega : f i-f m≤7999) (Int.natCast_nonneg q)
    have fit : (i-m).toNat*l≤7999*q := by
      have t : ((i-m).toNat:ℤ)*l≤7999*(q:ℤ) := by
        rw [mul_comm,Int.toNat_of_nonneg (by omega : 0 ≤ i-m)]
        exact d0.trans (da.le.trans d1)
      exact_mod_cast t
    have lower : i-m≤↑(7999*q/l:ℕ) := by
      rw [←Int.toNat_of_nonneg (by omega : 0 ≤ i-m)]
      exact_mod_cast (Nat.le_div_iff_mul_le lo).mpr fit
    exact Finset.mem_Icc.mpr ⟨le,by linarith only [lower]⟩
  have bill := Finset.card_le_card inside
  generalize 7999*q/l=t at bill ⊢
  rw [Int.card_Icc] at bill
  omega

def limit (a l q : ℕ) := min (count a q) (1+7999*q/l)

theorem bounded_region {x y : ℤ} {N a l : ℕ} (xy : x<y)
    (lo : 0<l) (left : l≤(y-x).toNat) (cap : N≤8000) :
    (Ground N ∩ region x y a).card ≤ ∑ q∈(Finset.Ico 1 a).filter (fun q => q∣(y-x).toNat), limit a l q := by
  let D := (Finset.Ico 1 a).filter fun q => q∣(y-x).toNat
  have sub : Ground N ∩ region x y a ⊆ D.biUnion (fun q => Ground N ∩ grid x y a q) := by
    intro z hz
    obtain ⟨hg,hr⟩ := Finset.mem_inter.mp hz
    obtain ⟨q,hq,hz⟩ := Finset.mem_biUnion.mp hr
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_inter.mpr ⟨hg,hz⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨mem,div⟩ := Finset.mem_filter.mp hq
  obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp mem
  apply le_min _ (spacing xy div lo left cap)
  exact (Finset.card_le_card Finset.inter_subset_right).trans
    (Finset.card_image_le.trans (numerator_bound pos lt))

#print axioms bounded_region
end JSP233.WeightWindow
