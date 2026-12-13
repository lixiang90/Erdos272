module

public import Erdos272.Retention.N3400.CoverCommon

@[expose] public section

namespace JSP233.RectangleAvoiders
open StarCompletion APGeometry PrivatePairExistence DenseDeletion40 IntrinsicTriples208
open PureSource208 SourceBridge208 CoreUnionSource200000 MixedCore200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

theorem pool_margin {N : ℕ} {S : Finset ℤ} (hi : N ≤ 2^12) (hS : S ⊆ Ground N)
    (bad : ¬IsAP S) (large : 122 ≤ S.card) : 60*(S.card : ℝ)^2/240 + (5/2)*(S.card-170) ≤ (Pool S).card := by
  have two : 2 ≤ S.card := by omega
  have sN : S.card ≤ N := by simpa only [ground_card] using Finset.card_le_card hS
  have maxle := maxAPSize_le_card S
  have split : MaxAPSize S + Defect S = S.card := by unfold Defect; omega
  have pos := crooked_defect_positive two bad
  let k := (51*S.card+99)/100
  have ks : 51*S.card ≤ 100*k := by dsimp [k]; omega
  by_cases big : k ≤ Defect S
  · have h := (DensePool158375.physical_quadratic (s := S.card) (e := k)
        (by dsimp [k]; omega)).trans (actual_source_of_defect two big)
    have hR : (k : ℝ)*(k+1) ≤ (Pool S).card := by exact_mod_cast h
    have ksR : 51*(S.card : ℝ) ≤ 100*k := by exact_mod_cast ks
    have square := pow_le_pow_left₀ (by positivity : (0:ℝ)≤51*S.card) ksR 2
    nlinarith only [hR,square,sq_nonneg ((S.card:ℝ)-125),Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α:=ℝ) S.card]
  · let a := MaxAPSize S
    have aN : a ≤ 2^12 := maxle.trans (sN.trans hi)
    have ha : 60 ≤ a := by dsimp [a,k] at *; omega
    have half : 49*S.card ≤ 100*a := by dsimp [a,k] at *; omega
    have haR : (60 : ℝ) ≤ a := by exact_mod_cast ha
    have factor := mul_le_mul_of_nonneg_right haR (Nat.cast_nonneg (α := ℝ) a)
    have u : 27*(a:ℝ)^2/100-15*a/4≤UnitBound a := by
      convert AnalyticCore180000.unit_quadratic
        (PrimeReciprocal180000.prime_reciprocal_half aN (by decide : 1≤12)) using 1
      push_cast
      ring
    have sourced := actual_union_core_source (S := S) two
    by_cases few : Defect S ≤ 1
    · have close : S.card ≤ a+1 := by dsimp [a]; omega
      have cr : (S.card : ℝ) ≤ a+1 := by exact_mod_cast close
      have price : 60*((a : ℝ)+1)^2/240 + (5/2)*((a:ℝ)+1-170) ≤ UnitBound a := by
        by_cases low : a≤2^8
        · have better : 27*(a:ℝ)^2/100-11*a/4≤UnitBound a := by
            convert AnalyticCore180000.unit_quadratic
              (PrimeReciprocal180000.prime_reciprocal_half low (by decide : 1≤8)) using 1
            push_cast; ring
          have al : (121:ℝ)≤a := by exact_mod_cast (show 121≤a by omega)
          nlinarith only [better,al,sq_nonneg ((a:ℝ)-144)]
        have al : (256:ℝ)≤a := by exact_mod_cast (show 256≤a by omega)
        nlinarith only [u,al,sq_nonneg ((a:ℝ)-256)]
      have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) S.card) cr 2
      have paid : UnitBound a ≤ (Pool S).card :=
        (show UnitBound a ≤ Defect S*UnitBound a by
          simpa only [one_mul] using Nat.mul_le_mul_right (UnitBound a) pos).trans sourced
      have pr : (UnitBound a : ℝ) ≤ (Pool S).card := by exact_mod_cast paid
      linarith only [sq,price,pr,cr]
    · by_cases mid : Defect S≤5
      · have close : (S.card:ℝ)≤a+5 := by exact_mod_cast (show S.card≤a+5 by dsimp [a]; omega)
        have pr : 2*(UnitBound a:ℝ)≤(Pool S).card := by
          exact_mod_cast (Nat.mul_le_mul_right _ (by omega : 2≤Defect S)).trans sourced
        have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) S.card) close 2
        nlinarith only [sq,pr,u,factor,haR,close]
      have cr : 49*(S.card : ℝ) ≤ 100*a := by exact_mod_cast half
      have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤49*S.card) cr 2
      have paid : 6*UnitBound a ≤ (Pool S).card :=
        (Nat.mul_le_mul_right (UnitBound a) (by omega : 6 ≤ Defect S)).trans sourced
      have pr : 6*(UnitBound a : ℝ) ≤ (Pool S).card := by exact_mod_cast paid
      have price : 207*(a : ℝ)^2/1000 ≤ UnitBound a := by nlinarith only [u,factor,haR]
      nlinarith only [sq,price,pr,haR,sq_nonneg ((S.card:ℝ)-217),Nat.cast_nonneg (α:=ℝ) S.card]
theorem pool {N : ℕ} {S : Finset ℤ} (hi : N ≤ 2^12) (hS : S ⊆ Ground N)
    (bad : ¬IsAP S) (large : 170 ≤ S.card) : 60*(S.card : ℝ)^2/240 ≤ (Pool S).card := by
  linarith only [pool_margin hi hS bad (by omega),show (170:ℝ)≤S.card by exact_mod_cast large]

#print axioms pool_margin
#print axioms pool
end
end JSP233.RectangleAvoiders
