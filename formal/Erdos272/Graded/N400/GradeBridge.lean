module

public import Erdos272.Graded.N400.GradeEnvelope
import all Erdos272.Graded.N400.GradeEnvelope
public import Erdos272.Graded.N400.GradeAffine
public import Erdos272.Graded.N400.GradeAvoiders
import all Erdos272.Graded.N400.GradeAvoiders
import all Erdos272.Graded.N400.GradeKernel
import all Erdos272.Graded.N400.GradeDense

@[expose] public section
namespace JSP233.GradeBridge
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012
open SourceBridge208 NearAP36 IntrinsicTriples208 CoreUnionSource200000
open StarArithmetic130000 CorrelatedSource118533 GradeWindow PrivatePairExistence
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {N c L R : ℕ} {F A : Finset (Finset ℤ)} {P T : Finset ℤ}

def initial (n : ℕ) := if n<697 then n/11-1 else 59

theorem base (lo : 580≤N) : 51 ≤ initial N := by unfold initial; split <;> omega

theorem length (lo : 400≤N) (hi : N<699) (g : Start N c L R F P T) (bad : B N<F.card) :
    ∀ S∈F, (c:ℤ)∉S → initial N<S.card := by
  intro S hs miss
  unfold initial
  by_cases high : 697≤N
  · have := GradeRoot.actual_omitter_size high hi g.legal g.near_card g.root hs miss
    split <;> omega
  have small := GradeEnvelope.rooted (by omega) (by omega) g.legal bad g.root
  have h := transversal (by omega) (by omega) g.legal bad small S (Finset.mem_filter.mpr ⟨hs,miss⟩)
  unfold reach at h
  split <;> omega

theorem spacing (lo : 400≤N) (hi : N<699) (g : Start N c L R F P T) (big : ∀ S∈F,(c:ℤ)∉S → initial N<S.card)
    (S) (hS : S∈F) (ap : IsAP S) (miss : (c:ℤ)∉S) : Step S≤11 := by
  have large := big S hS miss
  unfold initial at large
  have len : N<12*(S.card-1) := by split at large <;> omega
  have minLen : 36≤S.card := by split at large <;> omega
  have ne := isAP_nonempty ap
  have sub := g.legal.1 S hS
  have low := (mem_ground N _).mp (sub (low_spec ne).1)
  have high := (mem_ground N _).mp (sub (high_spec ne).1)
  have span := (ShortAP208.actual_root_position sub ap (by omega) (low_spec ne).1).2.2.2
  by_contra h
  have twelve : (12 : ℤ) ≤ Step S := by exact_mod_cast (by omega : 12 ≤ Step S)
  have bound := mul_le_mul_of_nonneg_left twelve (Int.natCast_nonneg (S.card-1))
  omega

/-- The same shadow bound is used initially and after each increase of
the minimum size. The parameter l refers to crooked avoiders. -/
theorem charge (lo : 400≤N) (hi : N<699) (g : Start N c L R F P T)
    (big : ∀ S∈F,(c:ℤ)∉S → initial N<S.card) {l j r : ℕ}
    (tab : GradeSeed.valid N l j (r+1)) (len : 36≤l)
    (least : ∀ S∈F,(c:ℤ)∉S → l≤S.card) : (Omitted N c F).card≤r := by
  let E := (CrookedMembers F).filter fun S => (c:ℤ)∉S
  have eq : (Omitted N c F).card=E.card := by
    unfold Omitted
    rw [←RootModel291012.avoiding_eq_omitted g.root]
    congr 1
    ext; simp [E,CrookedMembers,and_assoc]
  rw [eq]
  have large (S) (hs : S∈F) (small : S.card≤cutoff N) : (c:ℤ)∈S := by
    by_contra miss
    have := big S hs miss
    have : cutoff N ≤ initial N := by unfold cutoff initial; split_ifs <;> omega
    omega
  exact Nat.le_of_lt_succ (GradeSeed.count lo (by omega) g.root_mem g.legal g.near_card large
    tab len (by omega) least)

theorem start (lo : 580≤N) (hi : N<699) (g : Start N c L R F P T)
    (big : ∀ S∈F,(c:ℤ)∉S → initial N<S.card) :
    ((Omitted N c F).card:ℝ)≤508/100*N := by
  have test : (List.range' 580 119).all (fun n =>
      decide (GradeSeed.valid n (initial n+1) (73*n/100) (508*n/100+1)))=true := by
    iterate 5 (apply GradeSeed.chunk 20; · as_aux_lemma => decide +kernel)
    decide +kernel
  have h := charge (by omega) hi g big (of_decide_eq_true (List.all_eq_true.mp test N
    (List.mem_range'_1.mpr ⟨lo,by omega⟩))) (by have := base lo; omega)
    (fun S hs miss => big S hs miss)
  linarith only [show 100*((Omitted N c F).card:ℝ)≤508*N by
    exact_mod_cast (show 100*(Omitted N c F).card≤508*N by omega)]

/-- Separate the two possible small cores, then pay for the middle
range with a cubic. The longest cores contain the same adjacent pair. -/
theorem dense {t x v : ℝ} (lo : 580≤N) (hi : N<699) (law : Legal (Ground N) A)
    (bad : ∀ S∈A, ¬IsAP S) (large : ∀ S∈A,t*N≤S.card)
    (tl : 513/1000≤t) (th : t≤80/100) (pos : 0<x) (ok : 996/1000≤6*v*x)
    (left : x≤580*(25/100)*(179/1000)^2*(t-179/1000))
    (right : x≤580*(25/100)*(201/400)^2*(t-201/400)) :
    (A.card:ℝ)≤(1-t+v+6/1000)*N := by
  have np : (580:ℝ)≤N := by exact_mod_cast lo
  have nn := Nat.cast_nonneg (α:=ℝ) N
  let k := (201*N+399)/400
  let J := A.filter fun S => k≤MaxAPSize S
  let D := A.filter fun S => ¬k≤MaxAPSize S
  have split : J.card+D.card=A.card := Finset.card_filter_add_card_filter_not _
  have sub : J⊆A := Finset.filter_subset _ _
  have j : (J.card:ℝ)+t*N≤N+1 := by
    by_cases ne : J.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.cast_zero]
      linarith only [mul_le_mul_of_nonneg_right th nn,nn]
    obtain ⟨T,ht⟩ := ne
    have kg : 201*N≤400*k := by unfold k; omega
    have bound := GradeDense.exterior (Ω:=Ground N) (J:=J) (u:=(N:ℤ)/2)
      ⟨fun S hs => law.1 S (sub hs),fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
      (fun S hs => bad S (sub hs)) (by
        intro S hs
        have long := (Finset.mem_filter.mp hs).2
        exact GradeDense.middle (by omega) (law.1 S (sub hs)) (by omega)) ht
    rw [ground_card] at bound
    linarith only [large T (sub ht),show (J.card:ℝ)+T.card≤N+1 by exact_mod_cast bound]
  have off := GradeDense.few (by omega) hi np (by norm_num) law large
    (l:=179/1000) (by norm_num) (by linarith only [tl]) th pos ok left right
  change (D.card:ℝ)≤v*N+2 at off
  linarith only [j,off,np,show (J.card:ℝ)+D.card=A.card by exact_mod_cast split]

end
end JSP233.GradeBridge
