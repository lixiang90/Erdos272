module

public import Erdos272.Counting.N3400.CoverKernel

@[expose] public section
namespace JSP233.FocalWindow
open StarCompletion SourceBridge208 NearAP36 IntrinsicTriples208 CoreUnionSource200000
open scoped Classical BigOperators
set_option autoImplicit false

/-- Long progressions are intervals containing the same middle segment. -/
theorem centre {N k : ℕ} {S : Finset ℤ} (lo : 20≤N) (kg : 11*N≤20*k)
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
    (lo : 1700≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A) (two : 2≤A.card)
    (dense : ∀ T∈A, 1000*k+40*N≤1000*(T.card+1) ∨ 60*N≤100*k ∧ 1000*k+32*N≤1000*(T.card+1)) (hs : S∈A) (short : ¬k≤MaxAPSize S) :
    5*(N:ℝ)^2≤(Pool S).card := by
  obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne (by omega : 1<A.card) S
  have overlap := AP_card_le_max (law.2 S hs T ht ne.symm) Finset.inter_subset_left
  have count := Finset.card_union_add_card_inter S T
  have size := Finset.card_le_card (Finset.union_subset (law.1 S hs) (law.1 T ht))
  rw [ground_card] at size
  have s := dense S hs
  have t := dense T ht
  have pay := actual_union_core_source (S:=S) (by omega)
  let a : ℝ := MaxAPSize S
  have al : 304≤a := by dsimp only [a]; exact_mod_cast (show 304≤MaxAPSize S by omega)
  have bound' : MaxAPSize S≤2^12 := (maxAPSize_le_card S).trans
    ((show S.card≤N by simpa only [ground_card] using Finset.card_le_card (law.1 S hs)).trans hi)
  have better : 27*(a:ℝ)^2/100-15*a/4≤UnitBound (MaxAPSize S) := by
    convert AnalyticCore180000.unit_quadratic
      (PrimeReciprocal180000.prime_reciprocal_half bound' (by decide : 1≤12)) using 1
    push_cast
    ring
  have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
  have price : 257*a^2/1000≤UnitBound (MaxAPSize S) := by nlinarith only [better,prod,al]
  by_cases a0 : 59*N≤100*MaxAPSize S
  · have defect : 54≤Defect S := by unfold Defect; omega
    have cost : 54*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤59*(N:ℝ))
      (show 59*(N:ℝ)≤100*MaxAPSize S by exact_mod_cast (show 59*N≤100*MaxAPSize S by omega)) 2
    have big : 1000≤a := by dsimp only [a]; exact_mod_cast (show 1000≤MaxAPSize S by omega)
    have sharp : 266*a^2/1000≤UnitBound (MaxAPSize S) := by
      nlinarith only [better,mul_le_mul_of_nonneg_right big (show 0≤a by linarith only [big]),big]
    nlinarith only [sharp,cost,sq]
  by_cases a1 : 54*N≤100*MaxAPSize S
  · have defect : 68≤Defect S := by unfold Defect; omega
    have cost : 68*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤54*(N:ℝ))
      (show 54*(N:ℝ)≤100*MaxAPSize S by exact_mod_cast (show 54*N≤100*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a2 : 48*N≤100*MaxAPSize S
  · have defect : 85≤Defect S := by unfold Defect; omega
    have cost : 85*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤48*(N:ℝ))
      (show 48*(N:ℝ)≤100*MaxAPSize S by exact_mod_cast (show 48*N≤100*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a3 : 33*N≤100*MaxAPSize S
  · have defect : 187≤Defect S := by unfold Defect; omega
    have cost : 187*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤33*(N:ℝ))
      (show 33*(N:ℝ)≤100*MaxAPSize S by exact_mod_cast (show 33*N≤100*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a4 : 22*N≤100*MaxAPSize S
  · have defect : 442≤Defect S := by unfold Defect; omega
    have cost : 442*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤22*(N:ℝ))
      (show 22*(N:ℝ)≤100*MaxAPSize S by exact_mod_cast (show 22*N≤100*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  · have defect : 629≤Defect S := by unfold Defect; omega
    have cost : 629*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤89*(N:ℝ))
      (show 89*(N:ℝ)≤500*MaxAPSize S by exact_mod_cast (show 89*N≤500*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]

theorem exceptional {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1700≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (dense : ∀ S∈A, 1000*k+40*N≤1000*(S.card+1) ∨ 60*N≤100*k ∧ 1000*k+32*N≤1000*(S.card+1)) :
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
    (lo : 1700≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 1000*k+40*N≤1000*(S.card+1) ∨ 60*N≤100*k ∧ 1000*k+32*N≤1000*(S.card+1)) : A.card+2*k≤2*N+N/30 := by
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
          (fun S hs => centre (by omega) (by omega) (law.1 S (sub hs)) (Finset.mem_filter.mp hs).2)
        rw [ground_card] at cap
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]; omega
    have off : 30*D.card≤N := exceptional lo kg hi law dense
    have split : L.card+D.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) _
    omega
  · omega

#print axioms dense_crooked
end JSP233.FocalWindow
