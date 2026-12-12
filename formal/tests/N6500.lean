module

import PublicResults

namespace JSP233.N6500Tests
open RowWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 27 27 6500 6999 := band27
example : FiniteCuts19227.Band 33 33 6500 6999 := band33

example : RowWindow.saving 6500 30 1 225 = 48*6281 := by decide
example : RowSieve.limit 60 = 1061 := by decide +kernel
example : RowSieve.unit 60 = 1059 := by decide
example : RowSupply.key 4830 = 4829 := by decide
example : RowSupply.key 5040 = 5039 := by decide

example {n a k top : ℕ} {A : Finset (Finset ℤ)}
    (law : PublicResults.Legal (PublicResults.Ground n) A) (pos : 0<a)
    (len : ∀ S∈A,a+1+k≤S.card) (size : ∀ S∈A,S.card≤top)
    (few : ∀ S∈A,SourceBridge208.Defect S≤k) :
    (∑ S∈A,SourceBridge208.Defect S)+StrideWindow.second n a k*StrideWindow.rebate n a k+
      RowWindow.saving n a k top≤ConcentratedPopulation20258.budget n a k top :=
  RowWindow.improved law pos len size few

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 6500 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 6500 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 6500 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 6500 = 21123375 := by
  calc
    _ = PublicResults.B 6500 := PublicResults.paper_exact_value 6500 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 6999 = 24491251 := by
  calc
    _ = PublicResults.B 6999 := PublicResults.exact_value 6999 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms RowWindow.improved
#print axioms RowWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N6500Tests
