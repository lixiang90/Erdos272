module

public import Erdos272.Graded.N365.GradeBelowEscape
import all Erdos272.Graded.N365.GradeBelowMass

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 AnchorCompletion38 GradeWindow
open RowWindow.Row
open GradeRange (chunk)
open GradeCharge (marked coeff)
open IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

private def marks := [mark 30 1 16,mark 31 1 18,mark 32 1 16]

private def fitAt (n : ℕ) :=
  let b := (n-1)/12+1
  decide (CenterFill.fits n n 5 326 (credit marks n 31 326)
    (marked marks n 31+325*DegreeBudget n b+326*(20*b)))

private theorem bill (lo : 373≤N) (hi : N≤399) : fitAt N=true := by
  have rows : (List.range' 373 27).all fitAt=true := by
    iterate 5 (apply chunk 5; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact List.all_eq_true.mp rows N (List.mem_range'_1.mpr ⟨lo,by omega⟩)

/-- Three marks raise the price of crooked sets of size at least 31 to
326. Each earlier member contributes at least one private triple, so
only 325 is billed for it. This also excludes steps above eleven. -/
theorem retained (lo : 339≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F c (topSize N)) :
    ∀ T∈F,12*(T.card-1)<N → c∈T := by
  intro T ht short
  by_contra out
  have high : 373≤N := by
    have len := minimum (by omega) hi law bad root T (Finset.mem_filter.mpr ⟨ht,out⟩)
    unfold lower at len
    split_ifs at len <;> omega
  have hp : credit marks N 31 326+(N+1)/2≤326 := by unfold credit; omega
  have pay := trim (d:=5) (by omega) law hp
    (fun S hs sm => small_root (by omega) hi law bad root S hs (by omega)) ht out
  have base (S) (hs : S∈CrookedMembers F) : 1≤(Pool S).card := by
    obtain ⟨mem,no⟩ := Finset.mem_filter.mp hs
    exact GradeAvoiders.one_triple (by omega : N≤2^18) (law.1 S mem) no
      (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) mem)
  have rows := population_net (rs:=marks) (l:=31) (h:=326) (ρ:=0)
    (bs:=[23,28,29,30,31,32]) hi law base (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : before F 31⊆RootPart (CrookedMembers F) c := by
    intro S hs
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨mem,root S mem (by unfold topSize; split_ifs <;> omega)⟩
  have cap := (Finset.card_le_card sub).trans (MixedOmitter20258.actual_degree law ht out)
  have lim := cap.trans (degreeBudget_mono N (show T.card≤(N-1)/12+1 by omega))
  have fit := bill high hi
  unfold fitAt at fit
  have fit := of_decide_eq_true fit
  unfold CenterFill.fits at fit
  rw [B,Nat.choose_two_right] at bad
  rw [show (∑ i∈Finset.range (5+1),i.choose 2)=20 by decide] at pay
  simp only [show (326-1:ℕ)=325 by decide,Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at pay rows fit
  omega

end JSP233.GradeBelow
