module

public import Erdos272.Retention.N18000.LowerStart
public import Erdos272.Resources.MaximumCore208
public import Erdos272.Core.UnitPrivate32
public import Erdos272.Core.N180000.AnalyticCore180000

@[expose] public section
namespace JSP233.CoverWindow
open StarCompletion SourceBridge208 NearAP36 IntrinsicTriples208 CoreUnionSource200000
open scoped Classical BigOperators
set_option autoImplicit false

/-- Long progressions are intervals containing the same middle segment. -/
theorem centre {N k : ℕ} {S : Finset ℤ} (lo : 20≤N) (kg : 14*N≤25*k)
    (ground : S⊆Ground N) (long : k≤MaxAPSize S) :
    Finset.Icc ((N:ℤ)-(↑(k:ℕ))+1) (↑(k:ℕ):ℤ)⊆S := by
  have := maxAPSize_le_card S
  obtain ⟨a,d,pos,sub,_⟩ := MaximumCore208.actual_maximum_core (by omega) ground
  have bounds (i : ℕ) (hi : i<MaxAPSize S) :
      1≤(a:ℤ)+i*(d:ℤ) ∧ (a:ℤ)+i*(d:ℤ)≤N :=
    (mem_ground N _).mp (ground (sub ((mem_grid ..).mpr ⟨i,hi,rfl⟩)))
  have h0 := (bounds 0 (by omega)).1
  have h1 := (bounds (MaxAPSize S-1) (by omega)).2
  have hd : d=1 := by
    by_contra ne
    have prod := mul_le_mul_of_nonneg_left (by omega : (2:ℤ)≤d) (Int.natCast_nonneg (MaxAPSize S-1))
    simp only [Nat.cast_zero,zero_mul] at h0
    omega
  subst d
  simp only [Nat.cast_one,Nat.cast_zero,mul_one] at h0 h1
  intro z hz
  obtain ⟨low,high⟩ := Finset.mem_Icc.mp hz
  exact sub ((mem_grid ..).mpr ⟨(z-a).toNat,by omega,by simp only [Nat.cast_one,mul_one]; omega⟩)

theorem dense_price {N k : ℕ} {A : Finset (Finset ℤ)} {S : Finset ℤ}
    (lo : 3400≤N) (kg : 14*N≤25*k) (hi : N≤2^18) (law : Legal (Ground N) A) (two : 2≤A.card)
    (dense : ∀ T∈A, 50*k+N≤50*(T.card+1)) (hs : S∈A) (short : ¬k≤MaxAPSize S) :
    5*(N:ℝ)^2≤(Pool S).card := by
  obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne (by omega : 1<A.card) S
  have overlap := AP_card_le_max (law.2 S hs T ht ne.symm) Finset.inter_subset_left
  have count := Finset.card_union_add_card_inter S T
  have size := Finset.card_le_card (Finset.union_subset (law.1 S hs) (law.1 T ht))
  rw [ground_card] at size
  have s := dense S hs
  have t := dense T ht
  have bound : MaxAPSize S≤2^18 := by omega
  have pay := actual_union_core_source (S:=S) (by omega)
  have q := AnalyticCore180000.unit_large bound
  let a : ℝ := MaxAPSize S
  have al : 535≤a := by dsimp only [a]; exact_mod_cast (show 535≤MaxAPSize S by omega)
  have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
  have price : 26*a^2/100≤UnitBound (MaxAPSize S) := by nlinarith only [q,prod,al]
  by_cases big : 55*N≤100*MaxAPSize S
  · have defect : 64≤Defect S := by unfold Defect; omega
    have cost : 64*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤55*(N:ℝ))
      (show 55*(N:ℝ)≤100*MaxAPSize S by exact_mod_cast big) 2
    nlinarith only [price,cost,sq]
  by_cases mid : 11*N≤25*MaxAPSize S
  · have defect : 100≤Defect S := by unfold Defect; omega
    have cost : 100*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤11*(N:ℝ))
      (show 11*(N:ℝ)≤25*MaxAPSize S by exact_mod_cast mid) 2
    nlinarith only [price,cost,sq]
  by_cases upper : 8*N≤25*MaxAPSize S
  · have defect : 400≤Defect S := by unfold Defect; omega
    have cost : 400*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤8*(N:ℝ))
      (show 8*(N:ℝ)≤25*MaxAPSize S by exact_mod_cast upper) 2
    nlinarith only [price,cost,sq]

  · have defect : 800≤Defect S := by unfold Defect; omega
    have cost : 800*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤79*(N:ℝ))
      (show 79*(N:ℝ)≤500*MaxAPSize S by exact_mod_cast (show 79*N≤500*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]

theorem exceptional {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 3400≤N) (kg : 14*N≤25*k) (hi : N≤2^18) (law : Legal (Ground N) A)
    (dense : ∀ S∈A, 50*k+N≤50*(S.card+1)) :
    30*(A.filter fun S => ¬k≤MaxAPSize S).card≤N := by
  classical
  by_cases two : 2≤A.card
  · let D := A.filter fun S => ¬k≤MaxAPSize S
    have off : 30*D.card≤N := by
      have cap := actual_capacity law
      rw [ground_card] at cap
      have bound : (∑ S∈A,((Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
      have paid : (D.card:ℝ)*(5*(N:ℝ)^2)≤(N.choose 3:ℝ) := calc
        _ = ∑ _S∈D, 5*(N:ℝ)^2 := by simp
        _ ≤ ∑ S∈D,((Pool S).card:ℝ) := Finset.sum_le_sum (fun S hs =>
          dense_price lo kg hi law two dense (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2)
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)).trans bound
      rw [APResidual208.cast_choose_three] at paid
      have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
      have res : 30*(D.card:ℝ)≤N := by
        apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
        nlinarith only [paid,mul_le_mul_of_nonneg_right pos (Nat.cast_nonneg (α:=ℝ) N),pos]
      exact_mod_cast res
    exact off
  · have := Finset.card_filter_le A (fun S => ¬k≤MaxAPSize S)
    omega

theorem dense_crooked {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 3400≤N) (kg : 14*N≤25*k) (hi : N≤2^18) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 50*k+N≤50*(S.card+1)) : A.card+2*k≤2*N+N/30 := by
  classical
  by_cases two : 2≤A.card
  · let K := Finset.Icc ((N:ℤ)-k+1) (k:ℤ)
    let L := A.filter fun S => k≤MaxAPSize S
    let D := A.filter fun S => ¬k≤MaxAPSize S
    have sub : L⊆A := Finset.filter_subset _ _
    have onK : L.card+2*k≤2*N := by
      by_cases ne : L.Nonempty
      · have len : 2*k≤N+K.card := by dsimp only [K]; rw [Int.card_Icc]; omega
        have ap : IsAP K := UnitPrivate32.icc_isAP _ _ (by omega)
        have cap := AnchorGeometry38.actual_arbitrary_AP_anchor_ground_capacity (Ground N) K L
          ap (by omega) ne ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
          (fun S hs => bad S (sub hs))
          (fun S hs => centre (by omega) kg (law.1 S (sub hs)) (Finset.mem_filter.mp hs).2)
        rw [ground_card] at cap
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]; omega
    have off : 30*D.card≤N := exceptional lo kg hi law dense
    have split : L.card+D.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) _
    omega
  · omega

#print axioms dense_crooked
end JSP233.CoverWindow
