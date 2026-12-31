module

public import Erdos272.Graded.N400.GradeStart
public import Erdos272.Graded.N400.GradeProfile
public import Erdos272.Counting.N712.GapCoreKernel
public import Erdos272.Graded.N400.GradeRun
import all Erdos272.Graded.N400.GradeEnvelope
public import Erdos272.Graded.N400.GradeSupply
public import Erdos272.Retention.N724.FlankRestore
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.GradeWindow
open StarCompletion DenseDeletion40 RootModel291012 SourceBridge208 NearAP36
set_option autoImplicit false

theorem short_common {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} (lo : 400≤N) (hi : N≤696)
    (hc : c∈Ground N) (legal : Legal (Ground N) F) (bad : B N<F.card)
    (large : ∀ S∈F,S.card≤cutoff N → c∈S) : False := by
  have few := GradeOmitted.bound (by omega) (by omega) hc legal bad.le large
  have full (S) (hs : S∈F) (small : S.card≤reach N) : c∈S := by
    by_contra miss
    exact not_lt_of_ge small (transversal (by omega) (by omega) legal bad large S
      (Finset.mem_filter.mpr ⟨hs,miss⟩))
  have face := GradeCross.orient (by omega) (by omega) hc legal bad large few
  obtain ⟨H,d,L,R,P,T,_,card,g⟩ := GradeEnvelope.prepare (by omega) (by omega) hc legal bad full face
  exact GradeCycle.actual lo (by omega) g (by omega)

/-- Use the same projected bounds after either choice of reflection.
For the shorter window the transversal estimate supplies the missing
length assumption on all members, including progressions. -/
theorem common_upper {N : ℕ} {F : Finset (Finset ℤ)} (lo : 400≤N) (hi : N<699)
    (legal : Legal (Ground N) F) (root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S) :
    F.card≤B N := by
  classical
  by_contra! bad
  by_cases high : 697≤N
  · rcases GradeStart.actual_initial_preparation high hi legal bad.le root with paid|start
    · exact bad.not_ge paid
    obtain ⟨H,c,L,R,P,T,_,card,g⟩ := start
    exact GradeCycle.actual lo hi g (by omega)
  obtain ⟨c,hc,h⟩ := root
  have large := GradeEnvelope.rooted (by omega) (by omega) legal bad h
  exact short_common lo (by omega) hc legal bad large

end JSP233.GradeWindow
