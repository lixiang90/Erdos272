module

public import Erdos272.Global.N20258.FirstSparseCut20258
public import Erdos272.Counting.N20258.TwoTransversals20258

@[expose] public section
namespace JSP233.IntersectionDebit
open StarCompletion PrivatePairExistence FirstSparseCut20258
set_option autoImplicit false

/-- A quadratic intersection bound on a closed interval needs only its endpoints. -/
theorem convex {m v h i b L : ℕ} (lo : h ≤ i) (hi : i ≤ b) (top : b ≤ v)
    (left : h*m+(v-h)*(v-h)≤L) (right : b*m+(v-b)*(v-b)≤L) :
    i*m+(v-i)*(v-i)≤L := by
  zify [show h≤v by omega,show i≤v by omega,top] at left right ⊢
  by_cases slope : (h:ℤ)+i-2*v+m≤0
  · nlinarith only [left,mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤(i:ℤ)-h by omega) slope]
  · nlinarith only [right,mul_nonneg (show (0:ℤ)≤(b:ℤ)-i by omega)
      (show (0:ℤ)≤(b:ℤ)+i-2*v+m by omega)]

/-- Keep the saving for every point of the intersection in the two-transversal bound. -/
theorem debit {N m v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P Q : Finset ℤ}
    (two : 2≤N) (room : m+1≤N) (legal : Legal (Ground N) F) (cut : Cut N F m c T)
    (p : P∈F) (q : Q∈F) (pn : P.Nonempty) (qn : Q.Nonempty) (ps : P.card≤v) (qs : Q.card≤v)
    (fits : m.choose 2≤m*(N-2)) :
    let i := (P∩Q).card
    (CrookedMembers F).card+i*m.choose 2≤(i*m+(v-i)*(v-i))*(N-2) := by
  dsimp only
  have a := Finset.card_sdiff_add_card_inter P Q
  have b := Finset.card_sdiff_add_card_inter Q P
  rw [Finset.inter_comm Q P] at b
  have pair := Nat.mul_le_mul (show (P\Q).card≤v-(P∩Q).card by omega)
    (show (Q\P).card≤v-(P∩Q).card by omega)
  have bound := TwoTransversals20258.actual_two two room legal p pn q qn cut.crooked
  have both := Nat.add_le_add bound (le_refl ((P∩Q).card*m.choose 2))
  have exactCost := congrArg ((P∩Q).card * ·) (Nat.sub_add_cancel fits)
  rw [Nat.mul_add] at exactCost
  rw [Nat.add_mul,Nat.mul_assoc]
  have tail := Nat.mul_le_mul_right (N-2) pair
  omega

/-- The old population level 2001 already excludes the whole closed interval [18,39]. -/
theorem gap47 {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P Q : Finset ℤ}
    (room : 48≤N) (hi : N≤19460) (legal : Legal (Ground N) F) (cut : Cut N F 47 c T)
    (many : 2001*(N-2)<(CrookedMembers F).card) (p : P∈F) (q : Q∈F)
    (ps : P.card≤52) (qs : Q.card≤52) :
    (P∩Q).card<18 ∨ 39<(P∩Q).card := by
  by_contra! inside
  let i := (P∩Q).card
  obtain ⟨lo,up⟩ : 18 ≤ i ∧ i ≤ 39 := inside
  have meet : (P∩Q).Nonempty := Finset.card_pos.mp (show 0 < i by omega)
  have saving : (47 : ℕ).choose 2=1081 := by decide
  have count := debit (by omega) room legal cut p q
    (meet.mono Finset.inter_subset_left) (meet.mono Finset.inter_subset_right) ps qs (by rw [saving]; omega)
  change (CrookedMembers F).card+i*Nat.choose 47 2≤(i*47+(52-i)*(52-i))*(N-2) at count
  rw [saving] at count
  have quad : i*47+(52-i)*(52-i)≤2002 := convex lo up (by decide) (by decide) (by decide)
  have cap := count.trans (Nat.mul_le_mul_right (N-2) quad)
  omega

end JSP233.IntersectionDebit
