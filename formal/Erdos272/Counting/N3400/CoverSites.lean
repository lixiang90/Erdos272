module

public import Erdos272.Counting.N3400.CoverArea

@[expose] public section
namespace JSP233.CoverWindow
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open APClasses88404
noncomputable section
open scoped Classical BigOperators
set_option autoImplicit false

variable {n a k d : ℕ} {F : Finset (Finset ℤ)} {I S P : Finset ℤ} {x t : ℤ}

/-- The two pieces of a residue class left after removing an interval. -/
def zone (F : Finset (Finset ℤ)) (x : ℤ) := insert x (cover F x)

theorem zone_sub (law : Legal (Ground n) F) (h : x∈Ground n) : zone F x⊆Ground n :=
  Finset.insert_subset_iff.mpr ⟨h,cover_sub law x⟩

theorem zone_full (ne : (cover F x).Nonempty) : zone F x=cover F x := by
  obtain ⟨I,_,J,_,ix,_,e,_⟩ := extremes ne
  exact Finset.insert_eq_of_mem (show x∈cover F x by rw [e]; exact Finset.mem_union_left _ ix)

theorem zone_segment (F : Finset (Finset ℤ)) (x : ℤ) : ∃ l r, zone F x=Finset.Icc l r := by
  rcases (cover F x).eq_empty_or_nonempty with e|ne
  · exact ⟨x,x,by simp [zone,e]⟩
  obtain ⟨I,_,J,_,_,_,_,e⟩ := extremes ne
  exact ⟨_,_,(zone_full ne).trans e⟩

theorem zone_area (law : Legal (Ground n) F) :
    4*(StepAP F 1).card≤(∑ x∈Ground n,(zone F x).card)+4*n :=
  (area law).trans (Nat.add_le_add_right (Finset.sum_le_sum (fun x _ =>
    Finset.card_le_card (Finset.subset_insert x (cover F x)))) _)

theorem outside {w : ℕ} (hw : 0<w) (pos : 0<d) (tg : t∈Ground n) (sub : P⊆Ground n)
    (line : ∀ z∈P,(d:ℤ)∣z-t) (ig : I⊆Ground n) (len : w≤I.card)
    (seg : ∃ l r, I=Finset.Icc l r) : (P\I).card≤(n-w)/d+2 := by
  obtain ⟨l,r,rfl⟩ := seg
  rw [Int.card_Icc] at len
  have low := (mem_ground n l).mp (ig (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))
  have high := (mem_ground n r).mp (ig (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩))
  have part (Q : Finset ℤ) (inc : Q⊆P) (u v : ℕ)
      (fit : ∀ z∈Q,(u:ℤ)≤z ∧ z≤v) : Q.card≤(v-u)/d+1 := by
    have inj : Set.InjOn Int.toNat (Q : Set ℤ) := by
      intro i hi j hj eq
      have := fit i hi
      have := fit j hj
      omega
    rw [←Finset.card_image_of_injOn inj]
    apply APExterior50.actual_residue_interval_card (a:=t.toNat)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      have := fit z hz
      exact Finset.mem_Icc.mpr (by omega)
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      apply Nat.modEq_of_dvd
      have := fit z hz
      have := (mem_ground n _).mp tg
      rw [Int.toNat_of_nonneg (by omega : 0≤z),Int.toNat_of_nonneg (by omega : 0≤t)]
      exact line z (inc hz)
  let A := P.filter (fun z => z<l)
  let B := P.filter (fun z => r<z)
  have left := part A (Finset.filter_subset _ _) 1 l.toNat (fun z hz => by
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hz
    have := (mem_ground n z).mp (sub m)
    omega)
  have right := part B (Finset.filter_subset _ _) r.toNat n (fun z hz => by
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hz
    have := (mem_ground n z).mp (sub m)
    omega)
  have inc : P\Finset.Icc l r ⊆ A∪B := by
    intro z hz
    simp only [Finset.mem_sdiff,Finset.mem_Icc] at hz
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    rcases lt_or_ge z l with p|p
    · exact .inl ⟨hz.1,p⟩
    exact .inr ⟨hz.1,by omega⟩
  have sum : (l.toNat-1)/d+(n-r.toNat)/d ≤ (n-w)/d := by
    rw [Nat.le_div_iff_mul_le pos,Nat.add_mul]
    have := Nat.div_mul_le_self (l.toNat-1) d
    have := Nat.div_mul_le_self (n-r.toNat) d
    omega
  exact ((Finset.card_le_card inc).trans (Finset.card_union_le ..)).trans (by omega)

/-- Each end of this zone is attained by an actual member through x.
This costs at most two overlaps with the chosen core. -/
theorem missed (law : Legal (Ground n) F) (hs : S∈F)
    (core : MaximumAPCore S P) (ap : APAt (d:ℤ) t P)
    (large : a+1≤P.card) (few : (S\P).card≤k) (mark : x∈S\P) :
    a≤(P\zone F x).card+2*k+1 := by
  rcases (cover F x).eq_empty_or_nonempty with e|ne
  · have sz := Finset.card_sdiff_add_card_inter P (zone F x)
    have up : (P∩zone F x).card≤1 := by
      apply (Finset.card_le_card Finset.inter_subset_right).trans
      simp [zone,e]
    omega
  obtain ⟨I,i,J,j,ix,jx,e,_⟩ := extremes ne
  have bound (U) (h : U∈StepAP F 1) (u : x∈U) : (P∩U).card≤k+1 := by
    have := IntervalWindow.missed law hs (subset F 1 h) ⟨_,_,segment h⟩ core ap
      (show (P.card-1)+1≤P.card by omega) few mark u
    have := Finset.card_sdiff_add_card_inter P U
    omega
  have lim := Finset.card_union_le (P∩I) (P∩J)
  rw [←Finset.inter_union_distrib_left] at lim
  rw [zone_full ne,e]
  have := bound I i ix
  have := bound J j jx
  have := Finset.card_sdiff_add_card_inter P (I∪J)
  omega

#print axioms missed
end
end JSP233.CoverWindow
