module

public import Erdos272.Arithmetic.N2100.ExclusiveError

@[expose] public section
namespace JSP233.SplitRow
open CoprimeDensity52 TotientRows208 EndpointEval131
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def skipped (i : ℕ) := if 4∣i then (i/4).divisors.card else 0

/-- Multiplying by four embeds the divisors of i/4 into the zero terms
of the Möbius sum. The divisors 1 and i (or 1 and 2) remain. -/
private theorem facts {i : ℕ} (hi : 2≤ i) :
    (∑ d∈ i.divisors, |(ArithmeticFunction.moebius d : ℝ)|) + skipped i ≤ i.divisors.card ∧
    skipped i+2≤ i.divisors.card := by
  let D := i.divisors.filter fun d => 4∣d
  let A := i.divisors.filter fun d => ¬4∣d
  have partition : D.card+A.card=i.divisors.card := Finset.card_filter_add_card_filter_not (s:=i.divisors) (fun d=>4∣d)
  have saved : skipped i≤D.card := by
    unfold skipped
    split
    · next h =>
      apply Finset.card_le_card_of_injOn (fun z => 4*z)
      · intro z hz
        have s := Nat.dvd_of_mem_divisors hz
        have dv := Nat.mul_dvd_mul_left 4 s
        rw [Nat.mul_div_cancel' h] at dv
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,by omega⟩,dvd_mul_right _ _⟩
      · intro z _ y _ e
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0<4) e
    · omega
  have cap : (∑ d∈ i.divisors, |(ArithmeticFunction.moebius d:ℝ)|) ≤ (A.card:ℝ) := calc
    _ = ∑ d∈A, |(ArithmeticFunction.moebius d:ℝ)| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd miss
      have div : 4∣d := by by_contra h; exact miss (Finset.mem_filter.mpr ⟨hd,h⟩)
      have notsq : ¬ Squarefree d := by
        intro sq
        have u : IsUnit (2:ℕ) := sq 2 div
        have := Nat.isUnit_iff.mp u
        omega
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree notsq]
    _ ≤ ∑ _d∈A, (1:ℝ) := Finset.sum_le_sum fun d _ => TotientFloor29.moebius_abs_real_le_one d
    _ = _ := by simp
  have two : 2≤A.card := by
    let z := if 4∣i then 2 else i
    have zn : 1<z ∧ z∣i ∧ ¬4∣z := by
      dsimp only [z]
      split
      · next h => exact ⟨by decide, dvd_trans (by decide : 2∣4) h, by decide⟩
      · next h => exact ⟨hi,dvd_refl _,h⟩
    have inc : ({1,z}:Finset ℕ)⊆A := by
      intro d hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rw [show A=i.divisors.filter (fun d => ¬4∣d) from rfl]
      simp only [Finset.mem_filter,Nat.mem_divisors]
      rcases hd with hd|hd
      · subst d; exact ⟨⟨one_dvd _,by omega⟩,by decide⟩
      · subst d; exact ⟨⟨zn.2.1,by omega⟩,zn.2.2⟩
    have b := Finset.card_le_card inc
    rw [Finset.card_pair (by omega : 1≠z)] at b
    exact b
  refine ⟨?_,by omega⟩
  linarith only [cap,show (A.card:ℝ)+skipped i≤ i.divisors.card by
    exact_mod_cast (show A.card+skipped i≤ i.divisors.card by omega)]

def error (n : ℕ) := ∑ i∈Finset.Icc 2 n, ((i.divisors.card:ℝ)/2-1-(skipped i:ℝ)/2)

theorem mono {a b : ℕ} (ab : a≤b) : error a≤error b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ab)
  intro i h _
  have enough : (skipped i:ℝ)+2≤ i.divisors.card := by exact_mod_cast (facts (Finset.mem_Icc.mp h).1).2
  linarith only [enough]

theorem identity {n : ℕ} (pos : 1≤n) :
    2*error n=(d1Eval n:ℝ)+1-2*n-d1Eval (n/4) := by
  have first (u : ℕ) : (d1Eval u:ℝ)=∑ i∈Finset.Icc 1 u,(i.divisors.card:ℝ) := by
    rw [d1Eval_sound,←first_moment_eq,Nat.cast_sum]
  have drop : (∑ i∈Finset.Icc 2 n,(skipped i:ℝ))=d1Eval (n/4) := by
    rw [first]
    simp only [skipped,Nat.cast_ite,Nat.cast_zero,←Finset.sum_filter]
    refine Finset.sum_bij' (fun i _ => i/4) (fun j _ => 4*j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter,Finset.mem_Icc] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_filter,Finset.mem_Icc] at hj ⊢; omega
    · intro i hi; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
    · intro j _; omega
    · intro i _; rfl
  rw [error,Finset.sum_sub_distrib,←Finset.sum_div,drop]
  have q := row_error_identity pos
  rw [←first] at q
  unfold RowError at q
  linarith only [q]

theorem row_lower {i : ℕ} (hi : 2 ≤ i) (e : ℕ) :
    (e : ℝ) * (Nat.totient i : ℝ) / i - (i.divisors.card : ℝ) / 2 + 1 + (skipped i:ℝ) / 2 ≤
      (Row i e).card := by
  have hipos : 0 < i := by omega
  have hone : 1 ∈ i.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hsumMu : (∑ d ∈ i.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
    have hh := MixedFloor29.moebius_divisor_indicator i
    rw [ite_eq_right (by omega : i ≠ 1)] at hh
    exact_mod_cast hh
  have habs := (facts hi).1
  have hsingle : (∑ d ∈ i.divisors, if d = 1 then (1 : ℝ) else 0) = 1 := by simp [hone]
  have hmain : (∑ d ∈ i.divisors,
      (ArithmeticFunction.moebius d : ℝ) * ((e : ℝ) / d)) =
      (e : ℝ) * (Nat.totient i : ℝ) / i := by
    rw [mul_div_assoc, TotientFloor29.normalized_totient_identity i hipos, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hs := Finset.sum_le_sum (s := i.divisors)
    (fun d hd => signed_row_floor e (Nat.pos_of_mem_divisors hd))
  rw [← actual_row_moebius hipos e] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  have herrEq : (∑ d ∈ i.divisors,
      (|(ArithmeticFunction.moebius d : ℝ)| + (ArithmeticFunction.moebius d : ℝ)) / 2) =
      (∑ d ∈ i.divisors, |(ArithmeticFunction.moebius d : ℝ)|) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsumMu, add_zero]
  rw [hmain, herrEq, hsingle] at hs
  linarith only [hs, habs]

theorem rectangle_row_lower (C e : ℕ) :
    (e : ℝ) * TotientMass C - error C ≤ (coprimeRectangle C e).card := by
  have hrow : ∀ i ∈ Finset.Icc 1 C,
      (e : ℝ) * (Nat.totient i : ℝ) / i -
        (if i = 1 then 0 else (i.divisors.card : ℝ) / 2 - 1 - (skipped i:ℝ) / 2) ≤ (Row i e).card := by
    intro i hi
    by_cases hi1 : i = 1
    · subst i
      simp [Row]
    · rw [ite_eq_right hi1]
      have hh := row_lower (i := i) (by have hh := (Finset.mem_Icc.mp hi).1; omega) e
      linarith only [hh]
  have hs := Finset.sum_le_sum hrow
  rw [Finset.sum_sub_distrib] at hs
  have hmain : (∑ i ∈ Finset.Icc 1 C, (e : ℝ) * (Nat.totient i : ℝ) / i) =
      (e : ℝ) * TotientMass C := by simp only [TotientMass, Finset.mul_sum, mul_div_assoc]
  have herr : (∑ i ∈ Finset.Icc 1 C,
      if i = 1 then (0 : ℝ) else (i.divisors.card : ℝ) / 2 - 1 - (skipped i:ℝ) / 2) = error C := by
    by_cases hC : C = 0
    · subst C
      norm_num [error]
    · have hi : Finset.Icc 1 C = insert 1 (Finset.Icc 2 C) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hi, Finset.sum_insert (by simp)]
      simp only [ite_true, zero_add, error]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_right (by have hh := (Finset.mem_Icc.mp hi).1; omega)]
  rw [hmain, herr, ← actual_rectangle_rows] at hs
  exact hs

#print axioms rectangle_row_lower
#print axioms identity
end
end JSP233.SplitRow
