module

public import Erdos272.Counting.N8000.DoubleClass
public import Erdos272.Counting.APExterior50
public import Erdos272.Core.UnitPrivate32

@[expose] public section
namespace JSP233.IntervalWindow
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open scoped Classical BigOperators
set_option autoImplicit false

variable {n a k d : ℕ} {F : Finset (Finset ℤ)} {I S P : Finset ℤ} {x t : ℤ}

/-- The two pieces of a residue class left after removing an interval. -/
theorem outside (pos : 0<d) (tg : t∈Ground n) (sub : P⊆Ground n)
    (line : ∀ z∈P,(d:ℤ)∣z-t) (ig : I⊆Ground n) (len : 2200≤I.card)
    (seg : ∃ l r, I=Finset.Icc l r) : (P\I).card≤(n-2200)/d+2 := by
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
  have sum : (l.toNat-1)/d+(n-r.toNat)/d ≤ (n-2200)/d := by
    rw [Nat.le_div_iff_mul_le pos,Nat.add_mul]
    have := Nat.div_mul_le_self (l.toNat-1) d
    have := Nat.div_mul_le_self (n-r.toNat) d
    omega
  exact ((Finset.card_le_card inc).trans (Finset.card_union_le ..)).trans (by omega)

/-- The restriction of the interval to the core line is itself a progression.
A mark in I therefore leaves at most k+1 core points inside I. -/
theorem missed (law : Legal (Ground n) F) (hs : S∈F) (hi : I∈F)
    (seg : ∃ l r, I=Finset.Icc l r) (core : MaximumAPCore S P) (ap : APAt (d:ℤ) t P)
    (large : a+1≤P.card) (few : (S\P).card≤k) (mark : x∈S\P) (hit : x∈I) :
    a≤(P\I).card+k := by
  obtain ⟨l,r,rfl⟩ := seg
  have ne : S≠Finset.Icc l r := by
    intro eq
    have apS : IsAP S := by rw [eq]; exact UnitPrivate32.icc_isAP l r (by have := Finset.mem_Icc.mp hit; omega)
    have q := core.2.2 S (Finset.Subset.refl _) apS
    have := Finset.card_sdiff_add_card_eq_card core.1
    have := Finset.card_pos.mpr ⟨x,mark⟩
    omega
  have step : APAt (d:ℤ) t (P∩Finset.Icc l r) := by
    obtain ⟨pos,u,v,h⟩ := ap
    refine ⟨pos,max u l,min v r,fun z => ?_⟩
    simp only [Finset.mem_inter,Finset.mem_Icc,h,max_le_iff,le_min_iff]
    tauto
  have z := MarkedCoreEnds20258.marked_overlap law hs hi ne (maximum_core_is_maximal core)
    Finset.inter_subset_right ap step mark hit few (by decide : 2≤2) (fun _ => StepClass208.ratio_two)
    (fun U hu i => core.2.2 U i hu)
  simp only [←Finset.inter_assoc,Finset.inter_self,Nat.reduceSub,Nat.div_one] at z
  have := Finset.card_sdiff_add_card_inter P (Finset.Icc l r)
  omega

#print axioms outside
#print axioms missed
end JSP233.IntervalWindow
