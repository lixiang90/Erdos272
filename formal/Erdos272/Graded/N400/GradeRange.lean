module

public import Erdos272.Graded.N400.GradeUniform
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeRange
open StarCompletion GradeWindow GradeMass GradeBlock GradeCharge
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open PrefixCharge (safe rate)
open RowWindow (Row)
open OffsetLine (budget)
open CenterFill (fits)
open JointWindow (chargeAt)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {N m a b l d : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- The population estimate depends only on the legal family and its
minimum length. It can be used before choosing a centre or a cut. -/
def Full (a b l d : ℕ) : Prop :=
  ∀ {N : ℕ} {F : Finset (Finset ℤ)}, a≤N → N≤b → Legal (Ground N) F → B N<F.card →
    (∀ S∈F, 3≤S.card) → DegreeBudget N d<(before F l).card

def test (l d h ρ : ℕ) (rs : List Row) (n : ℕ) :=
  let p := min (h-(n+1)/2) (coeff rs n l/100)
  let f := marked rs n l+budget n l*ρ
  decide (fits n n 2 h p (f+h*DegreeBudget n d))

theorem full {h ρ : ℕ} (rs : List Row) (bs : List ℕ)
    (range : 400≤a ∧ b≤698 ∧ (b+1)/2≤h ∧ 9≤l) (height : h≤UniformNumeric84364.value 226)
    (ok : rs.all safe=true ∧ rate rs=0)
    (cells : GapCorePoint.cells rs l h ρ 2 bs=true)
    (check : (List.range' a (b+1-a)).all (test l d h ρ rs)=true) :
    Full a b l d := by
  intro N F lo hi law bad least
  have t := List.all_eq_true.mp check N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  have valid := of_decide_eq_true t
  have sh : GapCorePoint.short rs [] l l h (l-1) []=true := by
    simp [GapCorePoint.short,show l-(l-1)-1=0 by omega]
  have need := force (v:=3) (m:=l) (t:=3) (j:=l) (h:=h) (ρ:=ρ) (D:=h*DegreeBudget N d)
    (by omega : 400≤N) (by omega) law bad ⟨by omega,le_rfl⟩ (by omega) height
    (by simpa using ok.1 : (rs++([] : List Row)).all safe=true) (by simpa using cells) sh
    (by decide) least (by simpa [marked,amount,coeff] using valid)
  have pay : chargeAt [] l (l-1) h 3=h := ite_eq_left (by omega)
  dsimp only at need
  rw [pay,min_self,Nat.sub_self,ok.2,show rate []=0 by rfl] at need
  simp only [Nat.add_zero,Nat.zero_mul,Nat.zero_add] at need
  exact lt_of_not_ge fun le => need.not_ge (Nat.mul_le_mul_left _ le)

theorem below (p : Full a b l d) (lo : a≤N) (hi : N≤b)
    (law : Legal (Ground N) F) (bad : B N<F.card) (least : ∀ S∈F, 3≤S.card)
    (cut : Cut N F m c T) (md : m≤d) : m<l := by
  by_contra! fail
  have up : before F l⊆before F m := by
    intro S hs
    obtain ⟨v,s⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨v,s.trans_le fail⟩
  have cap : (before F m).card≤DegreeBudget N m :=
    GradeWeight.rooted law cut (Finset.Subset.refl _)
  exact (p lo hi law bad least).not_ge ((Finset.card_le_card up).trans
    (cap.trans (degreeBudget_mono N md)))

end JSP233.GradeRange
