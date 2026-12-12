module

public import Erdos272.Arithmetic.N4500.PrimitiveWeight
public import Mathlib.Data.Nat.Totient

@[expose] public section
namespace JSP233.ExclusiveWindow
open PrimitiveWindow (total Good expand grow split_cost)
open scoped BigOperators
open EdgeWindow (afterPrime)
noncomputable section
set_option autoImplicit false

/-- A denominator may give one missing gcd, or pay for up to 2u boundary
changes with t primitive sites available. These events exclude each other. -/
def price (u t : ℕ) := max 5 (10*u-t)

def fits : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → Bool
  | 0,n,p,f => decide (f 0 1≤324 ∧ n<p)
  | fuel+1,n,p,f =>
    decide (f 0 1≤324) && (List.range 12).all (fun j =>
      let u := n/p^(j+1)
      decide (u=0) || fits fuel u (afterPrime p) (expand f p (j+1)))

private theorem next_bound {p q m : ℕ} (lo : 2≤p) (pr : q.Prime) (qp : p≤q)
    (free : ¬q∣m) (small : ∀ r, r.Prime → r∣m → q≤r) :
    ∀ r, r.Prime → r∣m → afterPrime p≤r := by
  intro r hr div
  have h := small r hr div
  have ne : q≠r := by rintro rfl; exact free div
  unfold afterPrime
  split
  · omega
  have oq := pr.eq_two_or_odd
  have or' := hr.eq_two_or_odd
  omega

private theorem paid {fuel n p m : ℕ} {f : ℕ → ℕ → ℕ} (ok : fits fuel n p f=true)
    (good : Good f) (lo : 2≤p) (hi : n<8192) (pos : 0<m) (cap : m≤n)
    (small : ∀ r, Nat.Prime r → r∣m → p≤r) : total m f ≤ 324 := by
  induction fuel generalizing n p f m with
  | zero =>
    simp only [fits,decide_eq_true_eq] at ok
    by_cases one : m=1
    · simpa [one,total] using ok.1
    have pr := Nat.minFac_prime one
    have h := small _ pr (Nat.minFac_dvd m)
    have := Nat.le_of_dvd pos (Nat.minFac_dvd m)
    omega
  | succ fuel ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases one : m=1
    · simpa [one,total] using ok.1
    let q := m.minFac
    have pr : q.Prime := Nat.minFac_prime one
    have qm : q∣m := Nat.minFac_dvd m
    have qp := small q pr qm
    obtain ⟨k,d,free,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' q pr.ne_one
    have md : d∣m := by rw [eq]; exact dvd_mul_left _ _
    have dp := Nat.pos_of_dvd_of_pos md pos
    have kp : k≠0 := by
      rintro rfl
      simp only [pow_zero,one_mul] at eq
      exact free (eq ▸ qm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp
    have power := Nat.pow_le_pow_left qp (j+1)
    have size : p^(j+1)*d≤n := (Nat.mul_le_mul_right d power).trans (eq ▸ cap)
    have low := pow_pos (show 0<p by omega) (j+1)
    have up : d≤n/p^(j+1) := (Nat.le_div_iff_mul_le low).mpr (by rwa [mul_comm])
    have fit : j<12 := by
      by_contra! bad
      have big : 8192≤p^(j+1) := calc
        8192 = 2^13 := by decide
        _ ≤ p^13 := Nat.pow_le_pow_left lo _
        _ ≤ p^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.le_mul_of_pos_right (p^(j+1)) dp
      omega
    have h := List.all_eq_true.mp ok.2 j (List.mem_range.mpr fit)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    have least (r) (hr : Nat.Prime r) (rd : r∣d) : q≤r :=
      Nat.minFac_le_of_dvd hr.two_le (dvd_trans rd md)
    rw [eq]
    apply (split_cost pr free qp _ good).trans
    exact ih (h.resolve_left (by omega)) (grow good _ _) (by unfold afterPrime; split <;> omega)
      (lt_of_le_of_lt (Nat.div_le_self ..) hi) dp up (next_bound lo pr qp free least)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem uniform {g : ℕ} (pos : 0<g) (cap : g≤2299) : total g price ≤ 324 :=
  paid (m:=g) (by decide +kernel : fits 6 2299 2 price=true)
    (by unfold Good price; intros; omega) (by decide) (by decide) pos cap (fun _ pr _ => pr.two_le)

#print axioms uniform
end
end JSP233.ExclusiveWindow
