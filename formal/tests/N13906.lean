module

import PublicResults

namespace JSP233.N13906Tests
open FringeWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 36 38 13906 15852 := band36
example : FiniteCuts19227.Band 53 54 13906 15852 := band53

example {N : ℕ} {A : Finset (Finset ℤ)} (lo : 12500≤N) (hi : N≤2^18)
    (law : PublicResults.Legal (PublicResults.Ground N) A)
    (bad : ∀ S∈A, ¬PublicResults.IsAP S) (dense : ∀ S∈A, 61*N<100*S.card) :
    A.card≤5*N/6 := dense_crooked lo hi law bad dense

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 13906 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 13906 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 13906 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 13906 = 96684942 := by
  calc
    _ = PublicResults.B 13906 := PublicResults.paper_exact_value 13906 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 15852 = 125638989 := by
  calc
    _ = PublicResults.B 15852 := PublicResults.exact_value 15852 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms FringeWindow.dense_crooked
#print axioms FringeWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N13906Tests
