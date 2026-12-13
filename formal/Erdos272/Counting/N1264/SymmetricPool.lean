module

public import Erdos272.Retention.N3400.CoverCommon
public import Erdos272.Core.N88404.DenseCore88404
public import Erdos272.Arithmetic.N190000.PrimeHead190000

@[expose] public section

namespace JSP233.SymmetricAvoiders
open StarCompletion APGeometry PrivatePairExistence DenseDeletion40 IntrinsicTriples208
open PureSource208 SourceBridge208 CoreUnionSource200000 MixedCore200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open StarArithmetic130000 CorrelatedSource118533

/-- A single defect retains the contribution from the eight star classes.
The short prime sum is used only up to 256. Beyond that point the
quadratic slack absorbs the weaker dyadic estimate. -/
private theorem single {N : ℕ} {S : Finset ℤ} (hi : N ≤ 2^11) (ground : S ⊆ Ground N)
    (big : 106 ≤ S.card) (one : Defect S = 1) :
    (29/100)*(S.card:ℝ)^2-3*S.card ≤ (Pool S).card := by
  let a := MaxAPSize S
  have eq : S.card=a+1 := by
    have := maxAPSize_le_card S
    unfold Defect at one
    dsimp [a]; omega
  have al : 105 ≤ a := by omega
  have an : a ≤ 2^11 := by
    have : S.card ≤ N := by simpa only [ground_card] using Finset.card_le_card ground
    omega
  have src := actual_eight_star_source (by omega : N≤2^18) ground (by omega) (by change 12≤a; omega)
  rw [one,one_mul] at src
  have price : (UnitBound a:ℝ)+(Bonus Primes a:ℝ)≤(Pool S).card := by exact_mod_cast src
  have bonus := DenseBonus118533.bonus_quadratic (show 92≤a by omega)
  have square := PrimeSquare88404.prime_square_sum a
  rw [eq,Nat.cast_add,Nat.cast_one]
  by_cases low : a≤256
  · have u := DenseCore88404.unit_quadratic_of_bounds square (PrimeHead190000.small_reciprocal low)
    linarith only [price,bonus,u,sq_nonneg (a:ℝ),Nat.cast_nonneg (α:=ℝ) a]
  · have u := DenseCore88404.unit_quadratic_of_bounds square
      (PrimeReciprocal180000.prime_reciprocal_half an (by decide : 1≤11))
    norm_num only [Nat.cast_ofNat] at u
    have la : (257:ℝ)≤a := by exact_mod_cast (show 257≤a by omega)
    linarith only [price,bonus,u,la,sq_nonneg ((a:ℝ)-257)]

theorem pool_margin {N : ℕ} {S : Finset ℤ} (hi : N ≤ 2^11) (hS : S ⊆ Ground N)
    (bad : ¬IsAP S) (large : 106 ≤ S.card) : (29/100)*(S.card:ℝ)^2-3*S.card ≤ (Pool S).card := by
  have two : 2 ≤ S.card := by omega
  have sN : S.card ≤ N := by simpa only [ground_card] using Finset.card_le_card hS
  have maxle := maxAPSize_le_card S
  have split : MaxAPSize S + Defect S = S.card := by unfold Defect; omega
  have pos := crooked_defect_positive two bad
  by_cases one : Defect S=1
  · exact single hi hS large one
  let k := (54*S.card+99)/100
  by_cases big : k ≤ Defect S
  · have h := (DensePool158375.physical_quadratic (s := S.card) (e := k)
        (by dsimp [k]; omega)).trans (actual_source_of_defect two big)
    have hR : (k : ℝ)*(k+1) ≤ (Pool S).card := by exact_mod_cast h
    have ksR : 54*(S.card : ℝ) ≤ 100*k := by exact_mod_cast (show 54*S.card ≤ 100*k by dsimp [k]; omega)
    have square := pow_le_pow_left₀ (by positivity : (0:ℝ)≤54*S.card) ksR 2
    nlinarith only [hR,square,sq_nonneg (S.card:ℝ),Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α:=ℝ) S.card]
  let a := MaxAPSize S
  have aN : a ≤ 2^11 := maxle.trans (sN.trans hi)
  have ha : 49 ≤ a := by dsimp [a,k] at *; omega
  have haR : (49 : ℝ) ≤ a := by exact_mod_cast ha
  have factor := mul_le_mul_of_nonneg_right haR (Nat.cast_nonneg (α := ℝ) a)
  have u := DenseCore88404.unit_quadratic_of_bounds (PrimeSquare88404.prime_square_sum a)
    (PrimeReciprocal180000.prime_reciprocal_half aN (by decide : 1≤11))
  norm_num only [Nat.cast_ofNat] at u
  have sourced := actual_union_core_source (S := S) two
  by_cases mid : Defect S≤6
  · have close : (S.card:ℝ)≤a+6 := by exact_mod_cast (show S.card≤a+6 by dsimp [a]; omega)
    have pr : 2*(UnitBound a:ℝ)≤(Pool S).card := by
      exact_mod_cast (Nat.mul_le_mul_right _ (by omega : 2≤Defect S)).trans sourced
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) S.card) close 2
    linarith only [sq,pr,u,factor,haR,Nat.cast_nonneg (α:=ℝ) S.card]
  have cr : 46*(S.card : ℝ) ≤ 100*a := by
    exact_mod_cast (show 46*S.card≤100*a by dsimp [a,k] at *; omega)
  have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤46*S.card) cr 2
  have paid : 7*UnitBound a ≤ (Pool S).card :=
    (Nat.mul_le_mul_right (UnitBound a) (by omega : 7 ≤ Defect S)).trans sourced
  have pr : 7*(UnitBound a : ℝ) ≤ (Pool S).card := by exact_mod_cast paid
  linarith only [sq,pr,u,factor,haR,Nat.cast_nonneg (α:=ℝ) S.card]

theorem pool {N : ℕ} {S : Finset ℤ} (hi : N ≤ 2^11) (hS : S ⊆ Ground N)
    (bad : ¬IsAP S) (large : 300 ≤ S.card) : 7*(S.card : ℝ)^2/25 ≤ (Pool S).card := by
  have big : (300:ℝ)≤S.card := by exact_mod_cast large
  linarith only [pool_margin hi hS bad (by omega),mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) S.card)]

#print axioms pool_margin
#print axioms pool

end
end JSP233.SymmetricAvoiders
