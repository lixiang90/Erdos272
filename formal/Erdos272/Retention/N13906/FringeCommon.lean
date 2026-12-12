module

public import Erdos272.Retention.N13906.FringeStart
public import Erdos272.Retention.N13906.FringeAxes
public import Erdos272.Retention.N13906.FringeSupply
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.FringeWindow
open StarCompletion DenseDeletion40 RootModel291012
set_option autoImplicit false

/-- Once the two axes are bounded, the same 5/8 argument pays for the deleted
    members throughout the full range of the two root estimates. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 13906≤N) (hi : N<15853) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  have axes : (L:ℝ)<N/6 ∧ Width N L R<(N:ℝ)/4 := FringeAxes.actual lo (by omega) g
  have unit := RootFromAxes.actual_unit (by omega) (by omega) g axes.1.le axes.2.le
  have density := RootFromAxes.actual_density (by omega) (by omega) g axes.1.le axes.2.le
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
  have w : Width N L R<(N:ℝ)/4 := axes.2
  rw [width] at w
  have short : 4*(L+(N-R))<N := by exact_mod_cast (show 4*((L+(N-R):ℕ):ℝ)<N by linarith only [w])
  have gates := FringeRootSupply.actual_gates (by omega) (by omega) g left count unit
  exact DirectRestore20258.actual_restore_with_supply g (by omega) (by omega)
    (ShortSupply20258.of_gates (by omega) g.root_left g.left_right g.right_ground gates) count (by omega) iv

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 13906≤N) (hi : N<15853)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases FringeStart.actual_initial_preparation lo (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.FringeWindow
