module

public import Erdos272.Arithmetic.N1200.DescentParity

@[expose] public section
namespace JSP233.DescentPrice
open PrimitiveWindow (total Good expand grow split_cost)
open scoped BigOperators
open EdgeWindow (afterPrime)
noncomputable section
set_option autoImplicit false

open SpikeWeight (extra fits)

def Kind (k : ℕ) := k=4 ∨ k=5 ∨ k=6
instance (k : ℕ) : Decidable (Kind k) := by unfold Kind; infer_instance

def base (k : ℕ) := if k=4 then 131 else if k=5 then 187 else 249

def peaks (k : ℕ) : List (ℕ × ℕ) :=
  if k=4 then [(1260,60),(840,42),(1080,32),(720,24),(1200,18),(900,12),
    (420,10),(1008,8),(960,6),(360,4),(630,2)]
  else if k=5 then [(1260,86),(840,63),(1080,44),(720,34),(1200,22),
    (420,19),(900,15),(1008,11),(360,9),(960,7),(630,2)]
  else [(1260,122),(840,88),(1080,56),(720,46),(420,32),(1200,22),
    (1008,18),(900,18),(360,14),(960,4),(630,4)]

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
  | [],n,a,f => if n<13 then decide (f 0 1≤base k+extra a (peaks k))
      else fits (base k) 2 n 13 f
  | p::ps,n,a,f => (List.range 11).all fun j =>
    let u := n/p^j
    decide (u=0) || check k ps u (a*p^j) (expand f p j)

private theorem checked {k n a m : ℕ} {ps : List ℕ} {f : ℕ → ℕ → ℕ}
    (ok : check k ps n a f=true) (good : Good f) (hi : n<2048) (pos : 0<m) (cap : m≤n)
    (primes : ∀ p∈ps,Nat.Prime p) (small : ∀ r, Nat.Prime r → r∣m → r∈ps ∨ 13≤r) :
    total m f ≤ base k+extra (a*m) (peaks k) := by
  induction ps generalizing n a m f with
  | nil =>
    have least (r) (hr : Nat.Prime r) (d : r∣m) : 13≤r := (small r hr d).resolve_left (by simp)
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
    have nextPrime (r) (hr : Nat.Prime r) (rd : r∣d) : r∈ps ∨ 13≤r := by
      have ne : r≠p := by rintro rfl; exact free rd
      simpa [ne] using small r hr (dvd_trans rd md)
    have next := ih (h.resolve_left (by omega)) (grow good _ _)
      (lt_of_le_of_lt (Nat.div_le_self ..) hi) dp up (fun r hr => primes r (by simp [hr])) nextPrime
    rw [eq,←mul_assoc]
    exact (split_cost pr free le_rfl j good).trans next

set_option maxRecDepth 16000
set_option maxHeartbeats 5600000

theorem uniform {k g : ℕ} (use : Kind k) (pos : 0<g) (cap : g≤1262) :
    bill k g ≤ base k+extra g (peaks k) := by
  have ok : (List.range 11).all (fun j =>
      check k [3,5,7,11] (1262/2^j) (2^j) (halves k j))=true := by
    rcases use with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨j,d,free,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' 2 (by decide)
  have dp : 0<d := Nat.pos_of_ne_zero (right_ne_zero_of_mul (eq ▸ pos.ne' : 2^j*d≠0))
  have up : d≤1262/2^j := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm,←eq])
  have fit : j<11 := by
    by_contra! bad
    have big := Nat.pow_le_pow_right (by decide : 0<2) bad
    have := Nat.le_mul_of_pos_right (2^j) dp
    norm_num at big
    omega
  have small (r : ℕ) (hr : Nat.Prime r) (dvd : r∣d) : r∈[3,5,7,11] ∨ 13≤r := by
    by_cases h : 13≤r
    · exact Or.inr h
    left
    have ne : r≠2 := by rintro rfl; exact free dvd
    interval_cases r <;> first | decide | omega | exact False.elim (by revert hr; decide)
  rw [eq]
  exact (first k j d free).trans (checked (List.all_eq_true.mp ok j (List.mem_range.mpr fit))
    (grows k j) (lt_of_le_of_lt (Nat.div_le_self ..) (by decide)) dp up
    (by decide : ∀ p ∈ [3,5,7,11], Nat.Prime p) small)

#print axioms uniform
end
end JSP233.DescentPrice
