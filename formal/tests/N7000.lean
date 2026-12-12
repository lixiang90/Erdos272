module

import PublicResults

namespace JSP233.N7000Tests
open TripleWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 27 27 7000 7499 := band27
example : FiniteCuts19227.Band 33 33 7000 7499 := band33

example : TripleWindow.saving 7000 30 1 225 = 52*6100 := by decide

example : DoubleWindow.saving 7000 30 1 225 = 35*6100 := by decide
example : TripleWindow.width 60 = 1061 := by decide

example {n a k top : ℕ} {A : Finset (Finset ℤ)}
    (law : PublicResults.Legal (PublicResults.Ground n) A) (pos : 0<a)
    (len : ∀ S∈A,a+1+k≤S.card) (size : ∀ S∈A,S.card≤top)
    (few : ∀ S∈A,SourceBridge208.Defect S≤k) :
    (∑ S∈A,SourceBridge208.Defect S)+StrideWindow.second n a k*StrideWindow.rebate n a k+
      TripleWindow.saving n a k top≤ConcentratedPopulation20258.budget n a k top :=
  TripleWindow.improved law pos len size few

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 7000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 7000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 7000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 7000 = 24498250 := by
  calc
    _ = PublicResults.B 7000 := PublicResults.paper_exact_value 7000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 7499 = 28115626 := by
  calc
    _ = PublicResults.B 7499 := PublicResults.exact_value 7499 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms TripleWindow.improved
#print axioms TripleWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N7000Tests
