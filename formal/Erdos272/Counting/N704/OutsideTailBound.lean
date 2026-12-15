module

public import Erdos272.Counting.APTail208
public import Erdos272.Retention.N1500.MinimumTail

@[expose] public section
namespace JSP233.OutsideTailBound
open StarCompletion APGeometry APCount41 HarmonicAbel29 APTail208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Stop the inverse-square sum at N. The first seven terms are exact,
and the remaining terms are bounded by an integral over half-intervals. -/
theorem reciprocal {N : ℕ} (lo : 8≤N) (hi : N≤706) :
    (∑ d∈Finset.Icc 2 N,(1:ℝ)/(d:ℝ)^2)≤6437/10000 := by
  have parts : Finset.Icc 2 N = Finset.Icc 2 8 ∪ Finset.Icc (8+1) N := by
    ext d
    simp only [Finset.mem_union,Finset.mem_Icc];omega
  have dis : Disjoint (Finset.Icc 2 8) (Finset.Icc (8+1) N) := by
    simp only [Finset.disjoint_left,Finset.mem_Icc]
    omega
  rw [parts,Finset.sum_union dis]
  have paid := MinimumTail.truncated 8 N lo
  have last : 2/(2*(706:ℝ)+1) ≤ 2/(2*(N:ℝ)+1) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [show (N:ℝ)≤706 by exact_mod_cast hi]
  rw [show Finset.Icc (2:ℕ) 8={2,3,4,5,6,7,8} by decide]
  norm_num [Finset.sum_insert] at paid ⊢
  linarith only [paid,last]

theorem step_count {N : ℕ} {F : Finset (Finset ℤ)}
    (lo : 8≤N) (hi : N≤706) (hlegal : Legal (Ground N) F)
    (hAP : ∀ S ∈ F, IsAP S) (htwo : ∀ S ∈ F, 2 ≤ S.card)
    (hlarge : ∀ S ∈ F, 2 ≤ Step S) :
    (F.card : ℝ) ≤ (6437 / 40000 : ℝ) * N^2 + (N : ℝ) * (Harmonic N - 1) := by
  have hmaps : ∀ S ∈ F, Step S ∈ Finset.Icc 2 N := by
    intro S hS
    exact Finset.mem_Icc.mpr ⟨hlarge S hS,
      actual_step_bound (hlegal.1 S hS) (hAP S hS) (htwo S hS)⟩
  have hpart : (F.card : ℝ) =
      ∑ d ∈ Finset.Icc 2 N, ((F.filter (fun S => Step S = d)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmaps
  have hclass : ∀ d ∈ Finset.Icc 2 N,
      ((F.filter (fun S => Step S = d)).card : ℝ) ≤
        (N : ℝ)^2 / (4 * (d : ℝ)^2) + (N : ℝ) / d := by
    intro d hd
    have hsub : F.filter (fun S => Step S = d) ⊆ F := Finset.filter_subset _ _
    have hC : Legal (Ground N) (F.filter (fun S => Step S = d)) :=
      ⟨fun S hS => hlegal.1 S (hsub hS),
       fun S hS T hT hST => hlegal.2 S (hsub hS) T (hsub hT) hST⟩
    apply actual_same_step_two_count (by have hh := (Finset.mem_Icc.mp hd).1; omega)
      hC (fun S hS => htwo S (hsub hS))
    intro S hS
    obtain ⟨_, p, hp⟩ := actual_step (hAP S (hsub hS))
    exact ⟨p, by simpa only [(Finset.mem_filter.mp hS).2] using hp⟩
  have hsum : (F.card : ℝ) ≤
      (N : ℝ)^2 / 4 * (∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d : ℝ)^2) +
      (N : ℝ) * (Harmonic N - 1) := by
    calc
      _ ≤ ∑ d ∈ Finset.Icc 2 N,
          ((N : ℝ)^2 / (4 * (d : ℝ)^2) + (N : ℝ) / d) := by
        rw [hpart]
        exact Finset.sum_le_sum hclass
      _ = _ := by
        have hterm : ∀ d : ℕ,
            (N : ℝ)^2 / (4 * (d : ℝ)^2) + (N : ℝ) / d =
              (N : ℝ)^2 / 4 * (1 / (d : ℝ)^2) + (N : ℝ) * (1 / d) := by
          intro d
          ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          harmonic_tail_two (by omega)]
  have hquad := mul_le_mul_of_nonneg_left (reciprocal lo hi)
    (show (0 : ℝ) ≤ (N : ℝ)^2 / 4 by positivity)
  nlinarith only [hsum, hquad]

#print axioms step_count
end JSP233.OutsideTailBound
