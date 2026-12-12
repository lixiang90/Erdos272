module

import PublicResults

namespace JSP233.N15853Tests
open DenseWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 38 41 15853 17999 := band38
example : FiniteCuts19227.Band 63 66 15853 17999 := band63

example {N : ℕ} {A : Finset (Finset ℤ)} (lo : 15000≤N) (hi : N≤2^18)
    (law : PublicResults.Legal (PublicResults.Ground N) A)
    (bad : ∀ S∈A, ¬PublicResults.IsAP S) (dense : ∀ S∈A, 5*N<8*S.card) :
    A.card≤5*N/6 := dense_crooked lo hi law bad dense

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 15853 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 15853 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 15853 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 15853 = 125654842 := by
  calc
    _ = PublicResults.B 15853 := PublicResults.paper_exact_value 15853 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 17999 = 161977501 := by
  calc
    _ = PublicResults.B 17999 := PublicResults.exact_value 17999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms DenseWindow.dense_crooked
#print axioms DenseWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N15853Tests
