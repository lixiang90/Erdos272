module

import PublicResults

namespace JSP233.N18648Tests
open Compressed.Tariffs
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

example : PopulationRanges20258.Win 49 18648 18729 := StrideWindow.cut49

example : 2353*(18729 : ℕ)-116474 = 2347*(18729-2)+594 := by decide +kernel

example : StrideWindow.second 18729 44 4 = 222 ∧ StrideWindow.rebate 18729 44 4 = 5824 :=
  by decide +kernel

example : WindowCertificate.charge 18729 t20.source = 166707795301 ∧
    StrideWindow.charge 18729 t20.source = 159420302135 := by decide +kernel

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18648 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 18648 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 18648 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example : PublicResults.Value 18648 = 173869290 := by
  calc
    _ = PublicResults.B 18648 := PublicResults.paper_exact_value 18648 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 18729 = 175383039 := by
  calc
    _ = PublicResults.B 18729 := PublicResults.exact_value 18729 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms StrideWindow.shared_mark
#print axioms StrideWindow.cut49
#print axioms PublicResults.exact_value
end JSP233.N18648Tests
