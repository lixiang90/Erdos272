module

public import Erdos272.Counting.N12000.PowerMass

@[expose] public section
namespace JSP233.SpacingWindow
open StarCompletion DivisorWindow
open scoped Classical BigOperators
set_option autoImplicit false

/-- On a fixed denominator grid, the distance between its first and
last allowed numerators, multiplied by the anchor gap, is at most (N-1)q. -/
theorem spacing {x y : ℤ} {N a q l : ℕ} (xy : x<y) (div : q∣(y-x).toNat)
    (lo : 0<l) (left : l≤(y-x).toNat) (cap : N≤11000) :
    (Ground N ∩ grid x y a q).card≤1+10999*q/l := by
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
  have inside : I⊆Finset.Icc m (m+↑(10999*q/l:ℕ)) := by
    intro i hi
    have le : m ≤ i := Finset.min'_le I i hi
    have da : (y-x)*(i-m)=(f i-f m)*q := by
      linear_combination (eq m)-(eq i)
    have up := small i hi
    have d0 := mul_le_mul_of_nonneg_right (by omega : (l:ℤ)≤y-x) (show 0 ≤ i-m by omega)
    have d1 := mul_le_mul_of_nonneg_right (by omega : f i-f m≤10999) (Int.natCast_nonneg q)
    have fit : (i-m).toNat*l≤10999*q := by
      have t : ((i-m).toNat:ℤ)*l≤10999*(q:ℤ) := by
        rw [mul_comm,Int.toNat_of_nonneg (by omega : 0 ≤ i-m)]
        exact d0.trans (da.le.trans d1)
      exact_mod_cast t
    have lower : i-m≤↑(10999*q/l:ℕ) := by
      rw [←Int.toNat_of_nonneg (by omega : 0 ≤ i-m)]
      exact_mod_cast (Nat.le_div_iff_mul_le lo).mpr fit
    exact Finset.mem_Icc.mpr ⟨le,by linarith only [lower]⟩
  have bill := Finset.card_le_card inside
  generalize 10999*q/l=t at bill ⊢
  rw [Int.card_Icc] at bill
  omega

def limit (a l q : ℕ) := min (count a q) (1+10999*q/l)

private theorem divides {q : ℕ} (h : 1<q) : 1<factor q ∧ factor q∣q := by
  unfold factor
  split_ifs <;> first | exact ⟨h,dvd_refl _⟩ | omega

private theorem numerator_bound {a q : ℕ} (lo : 1≤q) (hi : q<a) :
    (numerators a q).card≤count a q := by
  let b := a-1
  let I := Finset.Icc ((q:ℤ)-b) (b:ℤ)
  have size : I.card=b+(b-q)+1 := by dsimp [I,b]; rw [Int.card_Icc]; omega
  by_cases one : q=1
  · apply (Finset.card_le_card (show numerators a q⊆I from Finset.filter_subset _ _)).trans
    unfold count
    simp only [ite_eq_left one]
    dsimp only [b] at *
    omega
  let p := factor q
  have h := (divides (by omega : 1<q)).1
  have pos : (0:ℤ)<p := by exact_mod_cast (show 0<p by exact lt_trans Nat.zero_lt_one h)
  let J := Finset.Icc (-((↑((b-q)/p:ℕ)):ℤ)) (↑(b/p:ℕ):ℤ)
  have low : (((b-q)/p:ℕ):ℤ)*p≤(b:ℤ)-q := by
    rw [←Nat.cast_sub (by dsimp [b]; omega : q≤b)]
    exact_mod_cast Nat.div_mul_le_self (b-q) p
  have high : ((b/p:ℕ):ℤ)*p≤(b:ℤ) := by exact_mod_cast Nat.div_mul_le_self b p
  have sub : J.image (fun i => i*(p:ℤ)) ⊆ I.filter (fun i => (p:ℤ)∣i) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,dvd_mul_left _ _⟩
    · linarith only [low,mul_le_mul_of_nonneg_right l pos.le]
    · exact (mul_le_mul_of_nonneg_right r pos.le).trans high
  have paid := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun i j eq => mul_right_cancel₀ pos.ne' eq)] at paid
  have interval (u v : ℕ) : (Finset.Icc (-(v:ℤ)) (u:ℤ)).card=u+v+1 := by
    rw [Int.card_Icc]; omega
  have len : J.card=b/p+(b-q)/p+1 := interval _ _
  have split := Finset.card_filter_add_card_filter_not (s:=I) (fun i => (p:ℤ)∣i)
  unfold numerators count
  simp only [one,false_or,ite_false]
  change (I.filter fun i => ¬(p:ℤ)∣i).card≤b+(b-q)-(b/p+(b-q)/p)
  omega

theorem bounded_region {x y : ℤ} {N a l : ℕ} (xy : x<y)
    (lo : 0<l) (left : l≤(y-x).toNat) (cap : N≤11000) :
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
end JSP233.SpacingWindow
