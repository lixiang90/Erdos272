module

public import Erdos272.Core.N736.TwoMarksSlice

@[expose] public section
namespace JSP233.TwoMarksSieve
open PrimePairResidue200000
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {a g s p q : ℕ} {r : ℤ} {T U : ℕ → Prop}

def Active (g s q : ℕ) := q.Prime ∧ q∣g ∧ ¬q∣s
def Hit (r : ℤ) (s q i : ℕ) := (q:ℤ) ∣ r-(s:ℤ)*i

private theorem separates {i j : ℕ} (h : Active g s q) (x : Hit r s q i)
    (y : Hit r s q j) (ij : i < j) : q ∣ j-i := by
  obtain ⟨u,_,cls⟩ := prime_bad_residue h.1 h.2.2 r
  have d := dvd_sub ((cls j).mp y) ((cls i).mp x)
  rw [show (j:ℤ)-u-(i-u)=↑(j-i : ℕ) by omega] at d
  exact Int.natCast_dvd_natCast.mp d

private theorem wide {i j : ℕ} (h : Active g s q) (x : Hit r s q i)
    (y : Hit r s q j) (ij : i < j) : q ≤ j-i :=
  Nat.le_of_dvd (by omega) (separates h x y ij)

private theorem three (hp : Active g s p) (hq : Active g s q) (p3 : 3 ≤ p) (q3 : 3 ≤ q)
    (start : ℕ) : ∃ i, start ≤ i ∧ i ≤ start+2 ∧ ¬Hit r s p i ∧ ¬Hit r s q i := by
  by_contra! fail
  have both (i) (l : start ≤ i) (u : i ≤ start+2) : Hit r s p i ∨ Hit r s q i :=
    or_iff_not_imp_left.mpr (fail i l u)
  have same {k : ℕ} (h : Active g s k) (b : 3 ≤ k) {i j} (x : Hit r s k i)
      (y : Hit r s k j) (u : i < j) (v : j ≤ i+2) : False := by
    have := wide h x y u
    omega
  rcases both start le_rfl (by omega) with x|x <;>
    rcases both (start+1) (by omega) (by omega) with y|y <;>
    rcases both (start+2) (by omega) le_rfl with z|z <;>
    first
    | exact same hp p3 x y (by omega) (by omega)
    | exact same hp p3 x z (by omega) (by omega)
    | exact same hp p3 y z (by omega) (by omega)
    | exact same hq q3 x y (by omega) (by omega)
    | exact same hq q3 x z (by omega) (by omega)
    | exact same hq q3 y z (by omega) (by omega)

private theorem prime5 (hq : q.Prime) (lo : 3 ≤ q) (ne : q≠3) : 5 ≤ q := by
  have : q≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hq
  omega

/-- Two large odd prime factors force a span of at least fifteen steps.
Otherwise only one odd residue class needs to be removed. -/
theorem indices (lo : 12 ≤ a) (hi : a≤15) (hs : 0 < s)
    (gap : Short a s T) (empty : s=1 → ∀ i, ¬T i)
    (edge : a=13 → s=3 → ∀ q, Active g s 2 → Active g s q → 5 ≤ q →
      ∀ i, T i → T (i+2) → T (i+4) → False)
    (bad : ∀ i, i < a → ¬T i → ¬U i → ∃ p, Active g s p ∧ Hit r s p i)
    (many : ∀ i, i < a → ∀ p q, Active g s p → Active g s q → p≠q → 15 ≤ p*q →
      ¬Hit r s p i → ¬Hit r s q i → U i) : 2≤((Finset.range a).filter U).card := by
  by_cases big : ∃ p q, Active g s p ∧ Active g s q ∧ 3 ≤ p ∧ 3 ≤ q ∧ p≠q
  · obtain ⟨p,q,hp,hq,p3,q3,ne⟩ := big
    have price : 15 ≤ p*q := by
      by_cases eq : p=3
      · exact Nat.mul_le_mul p3 (prime5 hq.1 q3 (by omega))
      · exact Nat.mul_le_mul (prime5 hp.1 p3 eq) q3
    obtain ⟨i,_,u,b,c⟩ := three (r:=r) hp hq p3 q3 0
    obtain ⟨j,l,v,d,e⟩ := three (r:=r) hp hq p3 q3 3
    exact Finset.one_lt_card.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        many i (by omega) p q hp hq ne price b c⟩,
      j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        many j (by omega) p q hp hq ne price d e⟩,by omega⟩
  by_cases double : Active g s 2 ∧ ∃ q, Active g s q ∧ 3 ≤ q
  swap
  · have cut : Short a 2 T := by
      intro i j t u h
      by_cases one : s=1
      · exact (empty one i t).elim
      exact (Nat.mul_le_mul_left _ (by omega : 2 ≤ s)).trans_lt (gap i j t u h)
    apply two_pairs lo cut
    intro i b v w
    by_contra! fail
    obtain ⟨p,hp,x⟩ := bad i (by omega) v fail.1
    obtain ⟨q,hq,y⟩ := bad (i+1) b w fail.2
    have p2 := hp.1.two_le
    have q2 := hq.1.two_le
    by_cases ne : p=q
    · subst q
      have := wide hp x y (by omega)
      omega
    by_cases ep : p=2
    · exact double ⟨ep ▸ hp,q,hq,by omega⟩
    by_cases eq : q=2
    · exact double ⟨eq ▸ hq,p,hp,by omega⟩
    exact big ⟨p,q,hp,hq,by omega,by omega,ne⟩
  obtain ⟨two,q,hq,q3⟩ := double
  obtain ⟨u,ul,avoid⟩ := prime_bad_residue two.1 two.2.2 r
  let k := 1-u
  have skip (i : ℕ) : ¬Hit r s 2 (k+2*i) := by
    intro bad
    have := (avoid _).mp bad
    norm_num at this
    unfold k at this
    omega
  let B i := Hit r s q (k+2*i)
  have apart (i j) (x : B i) (y : B j) (h : i < j) : q ≤ j-i := by
    have div := separates hq (i:=k+2*i) (j:=k+2*j) x y (by omega)
    rw [show k+2*j-(k+2*i)=2*(j-i) by omega] at div
    rcases hq.1.dvd_mul.mp div with l|l
    · have := Nat.le_of_dvd (by decide : 0<2) l
      omega
    · exact Nat.le_of_dvd (by omega) l
  have pick (i : ℕ) (b : k+2*i < a) (v : ¬T (k+2*i)) (w : ¬B i) : U (k+2*i) := by
    by_contra fail
    obtain ⟨p,hp,x⟩ := bad _ b v fail
    have low := hp.1.two_le
    by_cases two : p=2
    · exact skip i (two ▸ x)
    by_cases eq : p=q
    · subst p; exact w x
    exact big ⟨p,q,hp,hq,by omega,q3,eq⟩
  have hk : k<2 := by unfold k; omega
  by_cases one : s=1
  · have short : Short a 5 T := fun i _ t _ _ => (empty one i t).elim
    exact paired lo hi hk (by decide : 3≤5) q3 (by intro h; omega)
      (.inr le_rfl) short (by intro _ h; omega) apart pick
  have even := two.2.2
  have q5 (h : s=3) : 5 ≤ q := prime5 hq.1 q3 (fun e => hq.2.2 (by rw [e,h]))
  exact paired lo hi hk (by omega : 3 ≤ s) q3 q5 (by omega) gap
    (fun h m => edge h m q two hq (q5 m)) apart pick

#print axioms indices
end JSP233.TwoMarksSieve
