module

public import Erdos272.Counting.N18863.IntersectionDebit

@[expose] public section
namespace JSP233.IntersectionWindow
open StarCompletion PrivatePairExistence FirstSparseCut20258
set_option autoImplicit false

/-- At the only expensive endpoint each common site saves a full binomial term.
The same exclusion therefore works two population units below 2100. -/
theorem gap50 {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P Q : Finset ℤ}
    (room : 51 ≤ N) (hi : N ≤ 24502) (legal : Legal (Ground N) F) (cut : Cut N F 50 c T)
    (many : 2098*(N-2) < (CrookedMembers F).card) (p : P ∈ F) (q : Q ∈ F)
    (ps : P.card ≤ 50) (qs : Q.card ≤ 50) :
    (P ∩ Q).card < 11 ∨ 40 < (P ∩ Q).card := by
  by_contra! inside
  let i := (P ∩ Q).card
  obtain ⟨lo,up⟩ : 11 ≤ i ∧ i ≤ 40 := inside
  have meet := Finset.card_pos.mp (show 0 < (P ∩ Q).card by change 0 < i; omega)
  have saving : (50 : ℕ).choose 2 = 1225 := by decide
  have count := IntersectionDebit.debit (by omega) room legal cut p q
    (meet.mono Finset.inter_subset_left) (meet.mono Finset.inter_subset_right) ps qs (by rw [saving]; omega)
  change (CrookedMembers F).card+i*Nat.choose 50 2 ≤ (i*50+(50-i)*(50-i))*(N-2) at count
  rw [saving] at count
  by_cases inner : i ≤ 39
  · have cheap : i*50+(50-i)*(50-i) ≤ 2071 :=
      IntersectionDebit.convex lo inner (by decide) (by decide) (by decide)
    have bound := count.trans (Nat.mul_le_mul_right (N-2) cheap)
    omega
  · rw [show i=40 by omega] at count
    omega

end JSP233.IntersectionWindow
