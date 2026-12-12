module

public import Erdos272.Retention.N18000.LowerStart
public import Erdos272.Resources.MaximumCore208
public import Erdos272.Core.UnitPrivate32
public import Erdos272.Core.N180000.AnalyticCore180000

@[expose] public section
namespace JSP233.IntervalWindow
open StarCompletion SourceBridge208 NearAP36 IntrinsicTriples208 CoreUnionSource200000
open scoped Classical BigOperators
set_option autoImplicit false

/-- Every progression of size at least three fifths of the ambient length
is an interval and covers the same central fifth. -/
theorem centre {N : ℕ} {S : Finset ℤ} (lo : 20≤N)
    (ground : S⊆Ground N) (long : 3*N≤5*MaxAPSize S) :
    Finset.Icc ((N:ℤ)-(↑((3*N+4)/5:ℕ))+1) (↑((3*N+4)/5:ℕ):ℤ)⊆S := by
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

/-- A short core of a dense member must pay for many points outside it.
Above 59 percent of the ground we use the stronger core bound. -/
theorem dense_price {N : ℕ} {A : Finset (Finset ℤ)} {S : Finset ℤ}
    (lo : 4000≤N) (hi : N≤2^18) (law : Legal (Ground N) A) (two : 2≤A.card)
    (dense : ∀ T∈A, 62*N<100*T.card) (hs : S∈A) (short : ¬3*N≤5*MaxAPSize S) :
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
  have al : 950≤a := by dsimp only [a]; exact_mod_cast (show 950≤MaxAPSize S by omega)
  have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
  have price : 21*a^2/80≤UnitBound (MaxAPSize S) := by nlinarith only [q,prod,al]
  by_cases big : 59*N≤100*MaxAPSize S
  · have defect : 80≤Defect S := by unfold Defect; omega
    have cost : 80*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤59*(N:ℝ))
      (show 59*(N:ℝ)≤100*MaxAPSize S by exact_mod_cast big) 2
    nlinarith only [price,cost,sq]
  by_cases mid : 12*N≤25*MaxAPSize S
  · have defect : 110≤Defect S := by unfold Defect; omega
    have cost : 110*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤12*(N:ℝ))
      (show 12*(N:ℝ)≤25*MaxAPSize S by exact_mod_cast mid) 2
    nlinarith only [price,cost,sq]
  · have defect : 400≤Defect S := by unfold Defect; omega
    have cost : 400*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤11*(N:ℝ))
      (show 11*(N:ℝ)≤50*MaxAPSize S by exact_mod_cast (show 11*N≤50*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]

theorem exceptional {N : ℕ} {A : Finset (Finset ℤ)}
    (lo : 4000≤N) (hi : N≤2^18) (law : Legal (Ground N) A)
    (dense : ∀ S∈A, 62*N<100*S.card) :
    30*(A.filter fun S => ¬3*N≤5*MaxAPSize S).card≤N := by
  classical
  by_cases two : 2≤A.card
  · let D := A.filter fun S => ¬3*N≤5*MaxAPSize S
    have off : 30*D.card≤N := by
      have cap := actual_capacity law
      rw [ground_card] at cap
      have bound : (∑ S∈A,((Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
      have paid : (D.card:ℝ)*(5*(N:ℝ)^2)≤(N.choose 3:ℝ) := calc
        _ = ∑ _S∈D, 5*(N:ℝ)^2 := by simp
        _ ≤ ∑ S∈D,((Pool S).card:ℝ) := Finset.sum_le_sum (fun S hs =>
          dense_price lo hi law two dense (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2)
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)).trans bound
      rw [APResidual208.cast_choose_three] at paid
      have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
      have res : 30*(D.card:ℝ)≤N := by
        apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
        nlinarith only [paid,mul_le_mul_of_nonneg_right pos (Nat.cast_nonneg (α:=ℝ) N),pos]
      exact_mod_cast res
    exact off
  · have := Finset.card_filter_le A (fun S => ¬3*N≤5*MaxAPSize S)
    omega

theorem dense_crooked {N : ℕ} {A : Finset (Finset ℤ)}
    (lo : 4000≤N) (hi : N≤2^18) (law : Legal (Ground N) A)
    (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 62*N<100*S.card) : A.card≤5*N/6 := by
  classical
  by_cases two : 2≤A.card
  · let k := (3*N+4)/5
    let K := Finset.Icc ((N:ℤ)-k+1) (k:ℤ)
    let L := A.filter fun S => 3*N≤5*MaxAPSize S
    let D := A.filter fun S => ¬3*N≤5*MaxAPSize S
    have sub : L⊆A := Finset.filter_subset _ _
    have onK : 5*L.card≤4*N := by
      by_cases ne : L.Nonempty
      · have len : N≤5*K.card := by dsimp only [K,k]; rw [Int.card_Icc]; omega
        have ap : IsAP K := UnitPrivate32.icc_isAP _ _ (by dsimp [k]; omega)
        have cap := AnchorGeometry38.actual_arbitrary_AP_anchor_ground_capacity (Ground N) K L
          ap (by omega) ne ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
          (fun S hs => bad S (sub hs))
          (fun S hs => centre (by omega) (law.1 S (sub hs)) (Finset.mem_filter.mp hs).2)
        rw [ground_card] at cap
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]; omega
    have off : 30*D.card≤N := exceptional lo hi law dense
    have split : L.card+D.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) _
    omega
  · omega

#print axioms dense_crooked
end JSP233.IntervalWindow
