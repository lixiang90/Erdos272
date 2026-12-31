module

public import Erdos272.Global.N699.Global699
public import Erdos272.Graded.N400.GradeCommon
public import Erdos272.Graded.N400.GradeLong
public import Erdos272.Graded.N400.GradeTransversal
public import Erdos272.Graded.N400.GradeOmitted
public import Erdos272.Graded.N400.GradeNarrow
public import Erdos272.Graded.N400.GradeStop8
public import Erdos272.Graded.N400.GradePlateau
public import Erdos272.Graded.N400.GradeUpper
public import Erdos272.Graded.N400.GradeTake
public import Erdos272.Graded.N339.GradeCentreBand
public import Erdos272.Graded.N290.GradeZoneBand
public import Erdos272.Graded.N365.GradeBelowRun

@[expose] public section
namespace JSP233.GradeWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- These twelve cuts cover the additional sizes below 400 and form
the middle of the interval on the larger grounds. -/
theorem central_cuts {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 365≤N) (hi : N≤698) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) (low : 9≤m) (high : m≤20) : False := by
  by_cases front : N≤382
  · exact GradeOrbitBand.central lo front law bad cut low high
  by_cases small : N≤393
  · exact GradeBandBelow.central (by omega) small law bad cut low high
  have lo : 394≤N := by omega
  by_cases e : m=9
  · subst m; exact GradeTake.cut9 lo hi law bad cut
  by_cases e : m=10
  · subst m; exact GradeTake.cut10 lo hi law bad cut
  by_cases e : m=11
  · subst m; exact GradeTake.cut11 lo hi law bad cut
  by_cases top : N≤499
  · have choices : m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact GradeTake.cut12 lo top law bad cut
    · exact GradeTake.cut13 lo top law bad cut
    · exact GradeTake.cut14 lo top law bad cut
    · exact GradeTake.cut15 lo top law bad cut
    · exact GradeTake.cut16 lo top law bad cut
    · exact GradeTake.cut17 lo top law bad cut
    · exact GradeTake.cut18 lo top law bad cut
    · exact GradeTake.cut19 lo top law bad cut
    · exact GradeTake.cut20 lo top law bad cut
  exact GradeSeries.upper (by omega) hi law bad cut (by omega) high

/-- A common estimate for the entire rectangle of 299 sizes by seventeen cuts.
No cutoff depending on N or on the length of a shortest member is required. -/
theorem middle_excluded {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) (low : 7≤m) (last : m≤23) : False := by
  have high := GradeSeries.through20 lo hi law bad cut last
  by_cases e : m=7
  · subst m; exact GradeTake.cut7 lo hi law bad cut
  by_cases e : m=8
  · subst m; exact GradeTake.cut8 lo hi law bad cut
  exact central_cuts (by omega) hi law bad cut (by omega) high

open PrivatePairExistence SparseSmall39 AnchorCompletion38 Density41 in
/-- At the exceptional ground sizes the common point argument covers
one additional layer beyond the numerical cutoff. -/
theorem cut_small {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) : m≤cutoff N := by
  classical
  by_cases late : 697≤N
  · have := cut.sparse
    unfold cutoff
    split <;> omega
  by_contra! big
  have top : 12*cutoff N≤N := by unfold cutoff; split <;> omega
  have len : lastSize N≤cutoff N+1 := min_le_left ..
  have root (S) (hs : S∈CrookedMembers F) (sm : S.card<lastSize N) : c∈S := by
    by_contra no
    obtain ⟨mem,nonap⟩ := Finset.mem_filter.mp hs
    have sp : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr ⟨mem,nonap,by omega⟩
    have := cut.minimum S sp no
    omega
  apply short_common lo (by omega) cut.ground law bad
  intro S hs small
  by_contra miss
  exact bad.not_ge (short_omitter lo (by omega) law root hs miss small)

/-- All first empty intersections are excluded from ground size 400. -/
theorem cut_from_400 {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lb : 400≤N) (legal : Legal (Ground N) F) (cut : Cut N F m c T) : F.card≤B N := by
  by_cases large : 699≤N
  · exact CenterWindow.upper_bound large legal
  have hi : N≤698 := by omega
  by_contra! counter
  have small := cut_small lb hi legal counter cut
  have bounds := (GradeRange.interval lb hi legal counter cut small).1
  exact middle_excluded lb hi legal counter cut bounds.1 bounds.2

/-- The first empty intersection gives the bound without a common point. -/
theorem no_common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 400≤N)
    (legal : Legal (Ground N) F)
    (unrooted : ¬∃ c∈Ground N,∀ S∈Retained N 12 F,¬IsAP S → c∈S) : F.card≤B N := by
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter unrooted
  exact counter.not_ge (cut_from_400 lo legal cut)

/-- When the shorter ground has no shared point through size 30, the
first empty intersection has size between 9 and 20. -/
theorem below {N : ℕ} {F : Finset (Finset ℤ)} (lo : 365≤N) (hi : N≤399)
    (law : Legal (Ground N) F) : F.card≤B N := by
  by_contra! bad
  rcases GradeBelow.window (by omega) hi law bad with ⟨c,hc,root,_,_⟩|⟨m,c,T,rem,cut⟩
  · exact GradeBelow.common (by omega) hi hc law bad root
  unfold GradeBelow.Remains GradeBelow.bottom at rem
  split at rem
  · omega
  exact central_cuts lo (by omega) law bad (cut.sparse (by omega)) (by omega) (by omega)

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem above_square {N : ℕ} {F : Finset (Finset ℤ)} (lo : 294 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases first : N≤317
  · exact GradeSquareRun.upper lo first legal
  by_cases lower : N≤338
  · exact GradeTwinRun.upper (by omega) lower legal
  by_cases short : N≤364
  · exact GradeCentreRun.upper (by omega) short legal
  by_cases small : N≤399
  · exact below (by omega) small legal
  by_cases known : 699 ≤ N
  · exact CenterWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper (by omega) (by omega) legal commonRoot
  exact no_common_upper (by omega) legal commonRoot

/-- The last four grounds use the same completion both for the shadow
and for the multi-point mark prices. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 290 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases small : N≤293
  · exact GradeZoneRun.upper lo small legal
  exact above_square (by omega) legal

theorem exact_value (N : ℕ) (lo : 290 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 290 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

end JSP233.GradeWindow
