module

import PublicResults

namespace JSP233.N290Tests
set_option format.width 160
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

-- Use the original public definitions and no structural hypotheses.
example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 290 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound lo legal

example (N : ℕ) (lo : 290 ≤ N) : PublicResults.Value N = PublicResults.B N :=
  PublicResults.exact_value N lo

example (N : ℕ) (lo : 290 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card = PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card ≤ F.card :=
  PublicResults.optimal_family N lo

-- Neither side of a boundary may rely on the smaller cases of the conjecture.
private theorem at_size {n v : ℕ} (lo : 290 ≤ n) (h : PublicResults.B n = v) :
    PublicResults.Value n = v :=
  (PublicResults.paper_exact_value n lo).trans h

example : PublicResults.Value 290 = 41978 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 291 = 42268 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 292 = 42559 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 293 = 42852 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 294 = 43145 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 309 = 47664 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 310 = 47973 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 317 = 50166 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 318 = 50483 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 338 = 57038 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 339 = 57376 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 364 = 66157 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 365 = 66522 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 399 = 79501 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 400 = 79900 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 698 = 243428 := at_size (by decide) (by decide +kernel)
example : PublicResults.Value 699 = 244126 := at_size (by decide) (by decide +kernel)

-- The window below 400 and the last reduction before interval completion.
section
open GradeBelow
local instance (n m : ℕ) : Decidable (Remains n m) := by unfold Remains; infer_instance

example : ((List.range' 290 110).map fun n => topSize n+1-start n).sum = 2365 := by decide +kernel
example : ((List.range' 290 110).map fun n =>
    ((List.range 31).filter fun m => decide (Remains n m)).length).sum = 1585 := by decide +kernel

open StarCompletion in
example {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 290 ≤ N) (hi : N ≤ 317) (law : Legal (Ground N) F) (bad : B N < F.card)
    (rem : Remains N m) (sel : First N F m c T) : False := by
  obtain ⟨top, left, right⟩ := GradeSquareRun.reduce lo hi law bad rem sel
  exact GradeZoneRun.middle lo top law bad (sel.sparse (by omega)) left right
end

-- Check the common-point plans and the mixed truncation example at 319.
example : GradeChart.plans.length = 38 := by decide +kernel
example : GradeTern.ceiling 319 11 = 31462 ∧ GradeArcs.ceiling 319 11 = 33368 := by
  decide +kernel

-- The third pair of defect caps in the terminal estimate for cut 12.
example : ((GradeQuad.prices 12 291).map fun b => (b.three, b.z))[2]? = some (33476,33559) ∧
    GradeFour.mean 56 33 33476 33559 = 33507 := by
  decide +kernel

-- Reusing the intervals raises the deduction and its rounding allowance.
open RowWindow.Row in
example :
    let rs := [mark 226 1 118,mark 10 2 6,mark 11 2 11,mark 12 2 5,mark 13 2 7,
      mark 14 2 7,mark 15 2 11,mark 16 2 4]
    let ts := [mark 226 1 63]
    let b : GradeOmit.BandPrice := ⟨253,GradeBracket.cutoff 291 256,0⟩
    let widths := GradeTwin.widths [60,72,78,81,83,85,86,87,88,89,90,91,93,95] 291 12 11
    (253,16968) ∈ ((GradeGaps.bands 291 0 widths).map fun a => (a.w,a.u)) ∧
    GradeBracket.cutoff 291 253 = 16586 ∧ GradeSquare.reach 291 253 12 = (58,67) ∧
    GradeBlank.boundary 118 3692 12 33507 = 9 ∧
    GradeBlank.ceiling4 118 67 3692 12 33507 = 947676 ∧
    GradeSquare.count 291 10 12 58 67 33507 = 444 ∧
    (GradeGaps.sheet b rs ts 291 12 12 11 368).1 = 151 ∧
    GradeZone.net b rs ts 291 12 12 11 368 = 79 ∧
    GradeSquare.offer 291 10 12 (368-151) 89 253 33507 = (4,96348) ∧
    GradeSquare.offer 291 10 12 (368-79) 89 253 33507 = (5,128316) := by
  decide +kernel

#print axioms GradeWindow.common_upper
#print axioms GradeWindow.no_common_upper
#print axioms GradeChart.common
#print axioms GradeZone.complete
#print axioms GradeZoneRun.middle
#print axioms PublicResults.paper_exact_value
end JSP233.N290Tests