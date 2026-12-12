module

public import Erdos272.Counting.N3400.CoverKernel

@[expose] public section
namespace JSP233.PairedWindow
open StarCompletion SourceBridge208 NearAP36 IntrinsicTriples208 CoreUnionSource200000
open scoped Classical BigOperators
set_option autoImplicit false

open CoverWindow (centre)

theorem dense_price {N k : ℕ} {A : Finset (Finset ℤ)} {S : Finset ℤ}
    (lo : 1900≤N) (kg : 29*N≤50*k) (hi : N≤2^12) (law : Legal (Ground N) A) (two : 2≤A.card)
    (dense : ∀ T∈A, 1000*k+30*N≤1000*(T.card+1)) (hs : S∈A) (short : ¬k≤MaxAPSize S) :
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
  have al : 416≤a := by dsimp only [a]; exact_mod_cast (show 416≤MaxAPSize S by omega)
  have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
  have price : 257*a^2/1000≤UnitBound (MaxAPSize S) := by nlinarith only [q,prod,al]
  by_cases a0 : 23*N≤40*MaxAPSize S
  · have defect : 57≤Defect S := by unfold Defect; omega
    have cost : 57*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤23*(N:ℝ))
      (show 23*(N:ℝ)≤40*MaxAPSize S by exact_mod_cast (show 23*N≤40*MaxAPSize S by omega)) 2
    have bound' : MaxAPSize S≤2^12 := (maxAPSize_le_card S).trans
      ((show S.card≤N by simpa only [ground_card] using Finset.card_le_card (law.1 S hs)).trans hi)
    have big : 1000≤a := by dsimp only [a]; exact_mod_cast (show 1000≤MaxAPSize S by omega)
    have better : 27*(a:ℝ)^2/100-15*a/4≤UnitBound (MaxAPSize S) := by
      convert AnalyticCore180000.unit_quadratic
        (PrimeReciprocal180000.prime_reciprocal_half bound' (by decide : 1≤12)) using 1
      push_cast
      ring
    have sharp : 266*a^2/1000≤UnitBound (MaxAPSize S) := by
      nlinarith only [better,mul_le_mul_of_nonneg_right big (show 0≤a by linarith only [big]),big]
    nlinarith only [sharp,cost,sq]
  by_cases a1 : 11*N≤20*MaxAPSize S
  · have defect : 65≤Defect S := by unfold Defect; omega
    have cost : 65*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤11*(N:ℝ))
      (show 11*(N:ℝ)≤20*MaxAPSize S by exact_mod_cast (show 11*N≤20*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a2 : 12*N≤25*MaxAPSize S
  · have defect : 89≤Defect S := by unfold Defect; omega
    have cost : 89*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤12*(N:ℝ))
      (show 12*(N:ℝ)≤25*MaxAPSize S by exact_mod_cast (show 12*N≤25*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  by_cases a3 : 8*N≤25*MaxAPSize S
  · have defect : 200≤Defect S := by unfold Defect; omega
    have cost : 200*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤8*(N:ℝ))
      (show 8*(N:ℝ)≤25*MaxAPSize S by exact_mod_cast (show 8*N≤25*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]
  · have defect : 510≤Defect S := by unfold Defect; omega
    have cost : 510*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ defect).trans pay
    have sq := pow_le_pow_left₀ (by positivity : 0≤100*(N:ℝ))
      (show 100*(N:ℝ)≤500*MaxAPSize S by exact_mod_cast (show 100*N≤500*MaxAPSize S by omega)) 2
    nlinarith only [price,cost,sq]

theorem exceptional {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1900≤N) (kg : 29*N≤50*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (dense : ∀ S∈A, 1000*k+30*N≤1000*(S.card+1)) :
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
    (lo : 1900≤N) (kg : 29*N≤50*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 1000*k+30*N≤1000*(S.card+1)) : A.card+2*k≤2*N+N/30 := by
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
end JSP233.PairedWindow
