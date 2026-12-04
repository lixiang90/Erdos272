module

public import Erdos272.Arithmetic.N19016.Schedules43
public import Erdos272.Arithmetic.N19016.Schedules49
public import Erdos272.Arithmetic.N19016.Schedules51
public import Erdos272.Arithmetic.N19016.Schedules53
public import Erdos272.Arithmetic.N19016.Schedules55
public import Erdos272.Arithmetic.N19016.Schedules57
public import Erdos272.Arithmetic.N19016.Schedules59
public import Erdos272.Arithmetic.N19016.Schedules62
public import Erdos272.Arithmetic.N19016.Schedules66
public import Erdos272.Arithmetic.N19016.Schedules71
public import Erdos272.Arithmetic.N19016.HighCuts
public import Erdos272.Retention.N19016.RootStartWindow
public import Erdos272.Retention.N19016.RootAxesWindow
public import Erdos272.Retention.N19016.RootSupplyWindow
public import Erdos272.Retention.N19016.RootFromAxes
public import Erdos272.Counting.N19016.SmallOmitters
public import Erdos272.Retention.N20258.RootIntervals20258
public import Erdos272.Retention.N20258.DirectRestore20258
public import Erdos272.Counting.N94488.HalfTrace94488
public import Erdos272.Global.N40000.Global40000

@[expose] public section
namespace JSP233.Compressed
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258 RootModel291012
set_option autoImplicit false

private theorem middle (m : ℕ) (lo : 43≤m) (hi : m≤75) : Win m 19043 39999 := by
  interval_cases m
  · exact cut43
  · exact cut44
  · exact cut45
  · exact cut46
  · exact cut47
  · exact cut48
  · exact cut49
  · exact cut50
  · exact cut51
  · exact cut52
  · exact cut53
  · exact cut54
  · exact cut55
  · exact cut56
  · exact cut57
  · exact cut58
  · exact cut59
  · exact cut60
  · exact cut61
  · exact cut62
  · exact cut63
  · exact cut64
  · exact cut65
  · exact cut66
  · exact cut67
  · exact cut68
  · exact cut69
  · exact cut70
  · exact cut71
  · exact cut72
  · exact cut73
  · exact cut74
  · exact cut75

/-- Once the two axes are bounded, the same 5/8 argument pays for the deleted
    members throughout the full range of the two root estimates. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 18648≤N) (hi : N<2^16) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  have axes : (L:ℝ)<N/6 ∧ Width N L R<(N:ℝ)/4 := by
    by_cases low : N<19227
    · exact EarlyAxes.actual lo low g
    exact RootDimensions20258.actual_axes (by omega) hi g.root_mem g.legal g.near_card
      g.root_left g.left_right g.right_ground g.root g.right_member g.right_avoids g.right_lower
      g.left_member g.left_avoids g.left_upper g.outside
  have unit := RootFromAxes.actual_unit (by omega) hi g axes.1.le axes.2.le
  have density := RootFromAxes.actual_density (by omega) hi g axes.1.le axes.2.le
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have paid := HalfTrace94488.actual_high_density_card
    (by have h := g.root_left; omega : 1≤L) g.left_right g.right_ground g.legal omitted
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    (RootIntervals20258.actual_core g iv) (by
      intro S hs
      have h := density S (omitted hs) (Finset.mem_filter.mp hs).2
      have bound : 5*(N:ℝ)<8*S.card := by exact_mod_cast h
      linarith only [bound,axes.2])
  have left : 6*L<N := by exact_mod_cast (show 6*(L:ℝ)<N by linarith only [axes.1])
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  rw [width] at paid
  have count : (Omitted N c F).card+1≤L+(N-R) := by
    exact_mod_cast (show ((Omitted N c F).card:ℝ)+1≤(L+(N-R):ℕ) by linarith only [paid])
  have w := axes.2
  rw [width] at w
  have short : 4*(L+(N-R))<N := by exact_mod_cast (show 4*((L+(N-R):ℕ):ℝ)<N by linarith only [w])
  have gates : ShortSupplyProfile20258.Gates N c L (N-R) := by
    by_cases low : N<19227
    · exact EarlyRootSupply.actual_gates lo low g left count unit
    exact RootedSupply20258.actual_gates (by omega) hi g left count unit
  exact DirectRestore20258.actual_restore_with_supply g (by omega) (by omega)
    (ShortSupply20258.of_gates (by omega) g.root_left g.left_right g.right_ground gates) count (by omega) iv

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18648≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases EarlyStart.actual_initial_preparation lo hi legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

/-- The only threshold-dependent input left on this ground is a first cut of size at least 43. -/
theorem from_large_cut {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18863≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F)
    (pay : ∀ m c T, 43≤m → Cut N F m c T → F.card≤B N) : F.card≤B N := by
  by_cases common : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S
  · exact common_upper (by omega) hi legal common
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter common
  apply (not_le_of_gt counter)
  by_cases small : m≤42
  · apply SmallOmitters.cover42 (by omega) legal
    intro x hx
    obtain ⟨S,hs,miss,len⟩ := cut.crooked x hx
    exact ⟨S,hs,miss,len.trans small⟩
  exact pay m c T (by omega) cut

/-- Bound every legal family on its original ground, including all deleted members. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 19043≤N)
    (legal : Legal (Ground N) F) : F.card≤B N := by
  by_cases high : 40000≤N
  · exact Global40000.actual_original_upper_bound high legal
  apply from_large_cut (by omega) (by omega) legal
  intro m c T size cut
  by_cases mid : m≤75
  · exact middle m size mid lo (by omega) legal cut
  exact HighCuts.upper lo (by omega) (by omega) legal cut

theorem exact_value (N : ℕ) (lo : 19043≤N) : ExtremalValue45.Value N=B N := by
  apply (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr
  exact fun _ legal => upper_bound lo legal

theorem optimal_family (N : ℕ) (lo : 19043≤N) :
    ∃ F : Finset (Finset ℤ), Legal (Ground N) F ∧ F.card=B N ∧
      ∀ G : Finset (Finset ℤ), Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G hG => (upper_bound lo hG).trans card.ge⟩

theorem exact_value_19227 (N : ℕ) (lo : 19227≤N) : ExtremalValue45.Value N=B N :=
  exact_value N (by omega)

#print axioms common_upper
#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
#print axioms exact_value_19227
end JSP233.Compressed
