module

public import Erdos272.Retention.N7000.TripleStart
public import Erdos272.Retention.N7000.TripleProfile
public import Erdos272.Retention.N7000.TripleAxes
public import Erdos272.Retention.N7000.TripleRestore
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.TripleWindow
open StarCompletion DenseDeletion40 RootModel291012
set_option autoImplicit false

/-- First obtain the half-trace count at density above 642/1000.
For a short right fringe use the old quadratic close to the diagonal.
For a longer one, pay the variable part of the harmonic gap with its length. -/
private theorem restore {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 7000≤N) (hi : N<7500) (g : Start N c L R F P T) : F.card≤B N := by
  classical
  obtain ⟨amount,strong,span,unit,density⟩ := TripleAxes.actual lo hi g
  have iv := RootIntervals20258.actual_intervals g unit
  have omitted : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have paid := HalfTrace94488.actual_high_density_card
    (by have h := g.root_left; omega : 1≤L) g.left_right g.right_ground g.legal omitted
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    (RootIntervals20258.actual_core g iv) (by
      intro S hs
      have h := density S (omitted hs) (Finset.mem_filter.mp hs).2
      have bound : 642*(N:ℝ)<1000*S.card := by exact_mod_cast h
      linarith only [bound,span])
  have width : Width N L R=((L+(N-R):ℕ):ℝ) := by simp only [Width,Nat.cast_add,Nat.cast_sub g.right_ground]
  have e : ((Omitted N c F).card:ℝ)+1≤Width N L R := by linarith only [paid]
  have count : (Omitted N c F).card+1≤L+(N-R) := by
    rw [width] at e
    exact_mod_cast e
  have cl := g.root_left
  have nlo : (7000:ℝ)≤N := by exact_mod_cast lo
  have sharp := TripleAxes.sharpen nlo (Nat.cast_nonneg _) (by rw [width]; positivity) strong 0 (4/25) (27/100)
    (by linarith only [e]) (by norm_num [TripleAxes.Check,TripleAxes.Test])
    (by norm_num) (by norm_num [TripleAxes.Test])
  have left : 25*L≤4*N := by exact_mod_cast (show 25*(L:ℝ)≤4*N by linarith only [sharp.1])
  rw [width] at sharp
  have short : 100*(L+(N-R))≤27*N := by
    exact_mod_cast (show 100*((L+(N-R):ℕ):ℝ)≤27*N by linarith only [sharp.2])
  have limit : L≤1150 := by
    have h := TripleAxes.absolute (by exact_mod_cast (show N≤7499 by omega) : (N:ℝ)≤7499)
      (Nat.cast_nonneg L) strong (by linarith only [e])
    have ht : L<1151 := by exact_mod_cast h
    omega
  have gates : TripleSupply.Bounds N c L (N-R) := by
    apply TripleSupply.of_profile lo cl.le left limit short
    rw [Nat.cast_sub g.right_ground]
    unfold TripleProfile.Gates at amount
    linarith only [amount,e]
  exact TripleRestore.restore g (by omega) (by omega)
    (TripleSupply.supply lo hi (by exact_mod_cast ((mem_ground N (c : ℤ)).mp g.root_mem).1) g.root_left g.left_right g.right_ground gates) count gates iv

theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 7000≤N) (hi : N<7500)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  by_cases near : B N≤F.card
  · rcases TripleStart.actual_initial_preparation (by omega) (by omega) legal near root with paid|start
    · exact paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact card ▸ restore lo hi g
  · omega

#print axioms common_upper
end JSP233.TripleWindow
