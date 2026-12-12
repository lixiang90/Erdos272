module

import PublicResults

namespace JSP233.N6000Tests
open SlideWindow
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : FiniteCuts19227.Band 27 27 6000 6499 := band27
example : FiniteCuts19227.Band 33 33 6000 6499 := band33

example : SlideWindow.earned 30 27 1 (.mark 100 3 17) = 17 := by decide
example : SlideWindow.earned 30 27 1 (.mark 100 2 17) = 0 := by decide
example : SlideWindow.earned 30 27 1 (.pin 30 6 11) = 11 := by decide

example {n a k top : ℕ} {A : Finset (Finset ℤ)}
    (law : PublicResults.Legal (PublicResults.Ground n) A) (pos : 0<a)
    (len : ∀ S∈A,a+1≤SourceBridge208.MaxAPSize S) (size : ∀ S∈A,S.card≤top)
    (few : ∀ S∈A,SourceBridge208.Defect S≤k) :
    (∑ S∈A,SourceBridge208.Defect S)+StrideWindow.second n a k*StrideWindow.rebate n a k+
      RowWindow.saving n a k top≤ConcentratedPopulation20258.budget n a k top :=
  SlideWindow.improved law pos len size few

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 6000 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 6000 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 6000 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 6000 = 17998500 := by
  calc
    _ = PublicResults.B 6000 := PublicResults.paper_exact_value 6000 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 6499 = 21116876 := by
  calc
    _ = PublicResults.B 6499 := PublicResults.exact_value 6499 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms SlideWindow.improved
#print axioms SlideWindow.common_upper
#print axioms PublicResults.exact_value
end JSP233.N6000Tests
