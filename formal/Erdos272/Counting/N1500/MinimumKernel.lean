module

public import Erdos272.Counting.N3400.CoverKernel

@[expose] public section
namespace JSP233.MinimumWindow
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
    (lo : 1500≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A) (two : 2≤A.card)
    (dense : ∀ T∈A, 1000*k+45*N≤1000*(T.card+1)) (hs : S∈A) (short : ¬k≤MaxAPSize S) :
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
  have al : 280≤a := by dsimp only [a]; exact_mod_cast (show 280≤MaxAPSize S by omega)
  have bound' : MaxAPSize S≤2^12 := (maxAPSize_le_card S).trans
    ((show S.card≤N by simpa only [ground_card] using Finset.card_le_card (law.1 S hs)).trans hi)
  have better : 27*(a:ℝ)^2/100-15*a/4≤UnitBound (MaxAPSize S) := by
    convert AnalyticCore180000.unit_quadratic
      (PrimeReciprocal180000.prime_reciprocal_half bound' (by decide : 1≤12)) using 1
    push_cast
    ring
  have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
  have price : 256*a^2/1000≤UnitBound (MaxAPSize S) := by nlinarith only [better,prod,al]
  by_cases a1 : 540*N≤1000*MaxAPSize S
  · have defect : 67≤Defect S := by unfold Defect; omega
    have cost : 67*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤540*(N:ℝ))
      (show 540*(N:ℝ)≤1000*MaxAPSize S by exact_mod_cast (show 540*N≤1000*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a2 : 490*N≤1000*MaxAPSize S
  · have defect : 82≤Defect S := by unfold Defect; omega
    have cost : 82*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤490*(N:ℝ))
      (show 490*(N:ℝ)≤1000*MaxAPSize S by exact_mod_cast (show 490*N≤1000*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a3 : 355*N≤1000*MaxAPSize S
  · have defect : 157≤Defect S := by unfold Defect; omega
    have cost : 157*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤355*(N:ℝ))
      (show 355*(N:ℝ)≤1000*MaxAPSize S by exact_mod_cast (show 355*N≤1000*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a4 : 234*N≤1000*MaxAPSize S
  · have defect : 360≤Defect S := by unfold Defect; omega
    have cost : 360*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤234*(N:ℝ))
      (show 234*(N:ℝ)≤1000*MaxAPSize S by exact_mod_cast (show 234*N≤1000*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a5 : 210*N≤1000*MaxAPSize S
  · have defect : 541≤Defect S := by unfold Defect; omega
    have cost : 541*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤210*(N:ℝ))
      (show 210*(N:ℝ)≤1000*MaxAPSize S by exact_mod_cast (show 210*N≤1000*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  · have defect : 577≤Defect S := by unfold Defect; omega
    have cost : 577*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤188*(N:ℝ))
      (show 188*(N:ℝ)≤1000*MaxAPSize S by exact_mod_cast (show 188*N≤1000*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]

private theorem initial_price {N k : ℕ} {A : Finset (Finset ℤ)} {S : Finset ℤ}
    (lo : 1500≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A) (two : 2≤A.card)
    (dense : ∀ T∈A, 1000*k+24*N≤1000*(T.card+1)) (hs : S∈A) (short : ¬k≤MaxAPSize S) :
    2*(N:ℝ)^2≤(Pool S).card := by
  obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne (by omega : 1<A.card) S
  have overlap := AP_card_le_max (law.2 S hs T ht ne.symm) Finset.inter_subset_left
  have count := Finset.card_union_add_card_inter S T
  have size := Finset.card_le_card (Finset.union_subset (law.1 S hs) (law.1 T ht))
  rw [ground_card] at size
  have s := dense S hs
  have t := dense T ht
  have pay := actual_union_core_source (S:=S) (by omega)
  let a : ℝ := MaxAPSize S
  have al : 219≤a := by dsimp only [a]; exact_mod_cast (show 219≤MaxAPSize S by omega)
  have bound' : MaxAPSize S≤2^12 := (maxAPSize_le_card S).trans
    ((show S.card≤N by simpa only [ground_card] using Finset.card_le_card (law.1 S hs)).trans hi)
  have better : 27*(a:ℝ)^2/100-15*a/4≤UnitBound (MaxAPSize S) := by
    convert AnalyticCore180000.unit_quadratic
      (PrimeReciprocal180000.prime_reciprocal_half bound' (by decide : 1≤12)) using 1
    push_cast
    ring
  have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
  have price : 252*a^2/1000≤UnitBound (MaxAPSize S) := by nlinarith only [better,prod,al]
  by_cases a1 : 480*N≤1000*MaxAPSize S
  · have defect : 36≤Defect S := by unfold Defect; omega
    have cost : 36*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤480*(N:ℝ))
      (show 480*(N:ℝ)≤1000*MaxAPSize S by exact_mod_cast (show 480*N≤1000*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a2 : 250*N≤1000*MaxAPSize S
  · have defect : 139≤Defect S := by unfold Defect; omega
    have cost : 139*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤250*(N:ℝ))
      (show 250*(N:ℝ)≤1000*MaxAPSize S by exact_mod_cast (show 250*N≤1000*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  · have defect : 484≤Defect S := by unfold Defect; omega
    have cost : 484*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤146*(N:ℝ))
      (show 146*(N:ℝ)≤1000*MaxAPSize S by exact_mod_cast (show 146*N≤1000*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]

private theorem few {N k r : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1500≤N) (hr : r≤5) (law : Legal (Ground N) A)
    (price : 2≤A.card → ∀ S∈A, ¬k≤MaxAPSize S → (r:ℝ)*(N:ℝ)^2≤(Pool S).card) :
    6*r*(A.filter fun S => ¬k≤MaxAPSize S).card≤N := by
  classical
  by_cases two : 2≤A.card
  · let D := A.filter fun S => ¬k≤MaxAPSize S
    have off : 6*r*D.card≤N := by
      have cap := actual_capacity law
      rw [ground_card] at cap
      have bound : (∑ S∈A,((Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
      have paid : (D.card:ℝ)*((r:ℝ)*(N:ℝ)^2)≤(N.choose 3:ℝ) := calc
        _ = ∑ _S∈D, (r:ℝ)*(N:ℝ)^2 := by simp
        _ ≤ ∑ S∈D,((Pool S).card:ℝ) := Finset.sum_le_sum (fun S hs =>
          price two S (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2)
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)).trans bound
      rw [APResidual208.cast_choose_three] at paid
      have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
      have res : 6*(r:ℝ)*(D.card:ℝ)≤N := by
        apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
        nlinarith only [paid,mul_le_mul_of_nonneg_right pos (Nat.cast_nonneg (α:=ℝ) N),pos]
      exact_mod_cast res
    exact off
  · have := Finset.card_filter_le A (fun S => ¬k≤MaxAPSize S)
    have := Nat.mul_le_mul_right (A.filter fun S => ¬k≤MaxAPSize S).card hr
    rw [Nat.mul_assoc]
    omega

private theorem count_by_price {N k r : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1500≤N) (kg : 55*N≤100*k) (hr : r≤5) (pos : 0<r) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S)
    (price : 2≤A.card → ∀ S∈A, ¬k≤MaxAPSize S → (r:ℝ)*(N:ℝ)^2≤(Pool S).card) : A.card+2*k≤2*N+N/(6*r) := by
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
    have off : 6*r*D.card≤N := few lo hr law price
    have div : D.card≤N/(6*r) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      rwa [Nat.mul_comm]
    have split : L.card+D.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) _
    omega
  · have := Nat.zero_le (N/(6*r))
    omega

theorem exceptional {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1500≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (dense : ∀ S∈A, 1000*k+45*N≤1000*(S.card+1)) :
    30*(A.filter fun S => ¬k≤MaxAPSize S).card≤N := by
  exact few (r:=5) lo (by decide) law (fun two _ => dense_price lo kg hi law two dense)

theorem dense_crooked {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1500≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 1000*k+45*N≤1000*(S.card+1)) : A.card+2*k≤2*N+N/30 := by
  exact count_by_price (r:=5) lo kg (by decide) (by decide) law upper bad
    (fun two _ => dense_price lo kg hi law two dense)

theorem initial_count {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1500≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 1000*k+24*N≤1000*(S.card+1)) : A.card+2*k≤2*N+N/12 := by
  exact count_by_price (r:=2) lo kg (by decide) (by decide) law upper bad
    (fun two _ => initial_price lo kg hi law two dense)

#print axioms dense_crooked
end JSP233.MinimumWindow
