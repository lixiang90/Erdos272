module

import PublicResults

namespace JSP233.N8500Tests
open FibreWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 29 29 8500 8999 := band29
example : FiniteCuts19227.Band 39 40 8500 8999 := band39

example {N c R : ℕ} {F : Finset (Finset ℤ)}
    (root : (c:ℤ)∈PublicResults.Ground N) (rn : R≤N) (law : PublicResults.Legal (PublicResults.Ground N) F)
    (ap : ∀ S∈F, StarCompletion.IsAP S) (through : ∀ S∈F,(c:ℤ)∈S)
    (steps : ∀ S∈F,2≤APCount41.Step S)
    (ends : ∀ S∈F,APCount41.Low S≠(c:ℤ) ∧ (R:ℤ)≤APCount41.High S) :
    (F.card:ℝ)≤(129/200:ℝ)*c*((N:ℝ)-R)+(c:ℝ)*(HarmonicAbel29.Harmonic c-1) :=
  FibreExterior.total root rn law ap through steps ends

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 8500 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 8500 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 8500 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 8500 = 36122875 := by
  calc
    _ = PublicResults.B 8500 := PublicResults.paper_exact_value 8500 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 8999 = 40488751 := by
  calc
    _ = PublicResults.B 8999 := PublicResults.exact_value 8999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms FibreExterior.total
#print axioms FibreWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N8500Tests
