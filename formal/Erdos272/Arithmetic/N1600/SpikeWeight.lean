module

public import Erdos272.Arithmetic.N4500.PrimitiveWeight
public import Erdos272.Counting.N2100.ExclusiveMass

@[expose] public section
namespace JSP233.SpikeWeight
open PrimitiveWindow (total Good expand grow split_cost)
open scoped BigOperators
open EdgeWindow (afterPrime)
noncomputable section
set_option autoImplicit false

/-- A denominator may give one missing gcd, or pay for up to 2u boundary
changes with t primitive sites available. These events exclude each other. -/
def price (k u t : ℕ) := max k (k*(2*u)-t)

def base (k : ℕ) := if k=5 then 265 else if k=6 then 340 else ExclusiveWindow.bonus k

def peaks (k : ℕ) : List (ℕ × ℕ) :=
  if k=5 then [(1680,59),(1260,44),(1440,22),(840,19),(1080,2)]
  else if k=6 then [(1680,85),(1260,69),(1440,31),(840,35),(1080,5)]
  else []

def extra (g : ℕ) (ps : List (ℕ × ℕ)) :=
  (ps.map fun t => if g=t.1 then t.2 else 0).sum

/-- Once the small primes are removed, majorize the remaining primes
by replacing each with the least possible odd number. -/

def fits (b : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → Bool
  | 0,n,p,f => decide (f 0 1≤b ∧ n<p)
  | fuel+1,n,p,f =>
    decide (f 0 1≤b) && (List.range 12).all (fun j =>
      let u := n/p^(j+1)
      decide (u=0) || fits b fuel u (afterPrime p) (expand f p (j+1)))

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

private theorem paid {b fuel n p m : ℕ} {f : ℕ → ℕ → ℕ} (ok : fits b fuel n p f=true)
    (good : Good f) (lo : 2≤p) (hi : n<8192) (pos : 0<m) (cap : m≤n)
    (small : ∀ r, Nat.Prime r → r∣m → p≤r) : total m f ≤ b := by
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

/-- Keep the exact small-prime part so the exceptional distances can
be charged to their actual locations in the second transversal. -/
def check (k : ℕ) : List ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → Bool
  | [],n,a,f => if n<11 then decide (f 0 1≤base k+extra a (peaks k))
      else fits (base k) 3 n 11 f
  | p::ps,n,a,f => (List.range 11).all fun j =>
    let u := n/p^j
    decide (u=0) || check k ps u (a*p^j) (expand f p j)

private theorem checked {k n a m : ℕ} {ps : List ℕ} {f : ℕ → ℕ → ℕ}
    (ok : check k ps n a f=true) (good : Good f) (hi : n<2048) (pos : 0<m) (cap : m≤n)
    (primes : ∀ p∈ps,Nat.Prime p) (small : ∀ r, Nat.Prime r → r∣m → r∈ps ∨ 11≤r) :
    total m f ≤ base k+extra (a*m) (peaks k) := by
  induction ps generalizing n a m f with
  | nil =>
    have least (r) (hr : Nat.Prime r) (d : r∣m) : 11≤r := (small r hr d).resolve_left (by simp)
    rw [check] at ok
    split at ok
    · have one : m=1 := by
        by_contra ne
        have := least _ (Nat.minFac_prime ne) (Nat.minFac_dvd m)
        have := Nat.le_of_dvd pos (Nat.minFac_dvd m)
        omega
      simpa [one,total] using (of_decide_eq_true ok)
    · exact (paid ok good (by decide) (by omega) pos cap least).trans (Nat.le_add_right ..)
  | cons p ps ih =>
    have pr := primes p (by simp)
    obtain ⟨j,d,free,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p pr.ne_one
    have md : d∣m := by rw [eq]; exact dvd_mul_left _ _
    have dp := Nat.pos_of_dvd_of_pos md pos
    have up : d≤n/p^j := (Nat.le_div_iff_mul_le (pow_pos pr.pos j)).mpr (by rwa [mul_comm,←eq])
    have fit : j<11 := by
      by_contra! bad
      have big := (Nat.pow_le_pow_left pr.two_le 11).trans (Nat.pow_le_pow_right pr.pos bad)
      have := Nat.le_mul_of_pos_right (p^j) dp
      norm_num at big
      omega
    rw [check] at ok
    have h := List.all_eq_true.mp ok j (List.mem_range.mpr fit)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    have nextPrime (r) (hr : Nat.Prime r) (rd : r∣d) : r∈ps ∨ 11≤r := by
      have ne : r≠p := by rintro rfl; exact free rd
      simpa [ne] using small r hr (dvd_trans rd md)
    have next := ih (h.resolve_left (by omega)) (grow good _ _)
      (lt_of_le_of_lt (Nat.div_le_self ..) hi) dp up (fun r hr => primes r (by simp [hr])) nextPrime
    rw [eq,←mul_assoc]
    exact (split_cost pr free le_rfl j good).trans next

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem uniform {k g : ℕ} (use : k=5 ∨ k=6) (pos : 0<g) (cap : g≤1699) :
    total g (price k) ≤ base k+extra g (peaks k) := by
  have ok : check k [2,3,5,7] 1699 1 (price k)=true := by
    rcases use with rfl|rfl <;> decide +kernel
  have good : Good (price k) := by
    intro a b c d ab dc
    have := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 2 ab)
    unfold price
    omega
  simpa only [one_mul] using checked ok good (by decide) pos cap
    (by decide : ∀ p ∈ [2,3,5,7], Nat.Prime p) (by
      intro r hr _
      by_cases h : 11≤r
      · exact Or.inr h
      left
      interval_cases r <;> first | decide | exact False.elim (by revert hr; decide))

#print axioms uniform
end
end JSP233.SpikeWeight
