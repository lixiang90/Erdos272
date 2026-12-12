module

public import Erdos272.Retention.N7500.WeightStart
public import Erdos272.Retention.N7500.WeightProfile
public import Erdos272.Retention.N7500.WeightAxes
public import Erdos272.Retention.N7500.WeightRestore
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.WeightWindow
open StarCompletion DenseDeletion40 RootModel291012
set_option autoImplicit false

/-- First obtain the half-trace count at density above 636/1000.
For a short right fringe use the old quadratic close to the diagonal.
For a longer one, pay the variable part of the harmonic gap with its length. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 7500≤N) (hi : N<8000) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨amount,strong,span,unit,density⟩ := WeightAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have paid := HalfTrace94488.actual_high_density_card
    (by have h := g.root_left; omega : 1≤L) g.left_right g.right_ground g.legal omitted
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    (RootIntervals20258.actual_core g iv) (by
      intro S hs
      have h := density S (omitted hs) (Finset.mem_filter.mp hs).2
      have bound : 636*(N:ℝ)<1000*S.card := by exact_mod_cast h
      linarith only [bound,span])
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have e : ((Omitted N c F).card:ℝ)+1≤Width N L R := by linarith only [paid]
  have count : (Omitted N c F).card+1≤L+(N-R) := by
    rw [width] at e
    exact_mod_cast e
  have cl := g.root_left
  have nlo : (7500:ℝ)≤N := by exact_mod_cast lo
  have sharp := WeightAxes.sharpen nlo (Nat.cast_nonneg _) (by rw [width]; positivity) strong 0 (767/5000) (259/1000)
    (by linarith only [e]) (by norm_num [WeightAxes.Check,WeightAxes.Test])
    (by norm_num) (by norm_num [WeightAxes.Test])
  have left : 5000*L≤767*N := by exact_mod_cast (show 5000*(L:ℝ)≤767*N by linarith only [sharp.1])
  rw [width] at sharp
  have short : 1000*(L+(N-R))≤259*N := by
    exact_mod_cast (show 1000*((L+(N-R):ℕ):ℝ)≤259*N by linarith only [sharp.2])
  have gates : WeightSupply.Bounds N c L (N-R) := by
    apply WeightSupply.of_profile lo cl.le left short
    rw [Nat.cast_sub g.right_ground]
    unfold WeightProfile.Gates at amount
    linarith only [amount,e]
  exact WeightRestore.restore g (by omega) (by omega)
    (WeightSupply.supply (by omega) g.root_left g.left_right g.right_ground gates) count gates iv

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 7500≤N) (hi : N<8000)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases WeightStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.WeightWindow
