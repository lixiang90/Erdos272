module

public import Erdos272.Arithmetic.N850.ChainFee

@[expose] public section
namespace JSP233.ChainCost
open ReachCost (Good whole grow split_cost enrich)
open PrimitiveWindow (total expand)
open scoped BigOperators
open SpikeWeight (extra fits)
open EdgeWindow (afterPrime)
noncomputable section
set_option autoImplicit false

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
    (good : PrimitiveWindow.Good f) (lo : 2≤p) (hi : n<8192) (pos : 0<m) (cap : m≤n)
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
    apply (PrimitiveWindow.split_cost pr free qp _ good).trans
    exact ih (h.resolve_left (by omega)) (PrimitiveWindow.grow good _ _) (by unfold afterPrime; split <;> omega)
      (lt_of_le_of_lt (Nat.div_le_self ..) hi) dp up (next_bound lo pr qp free least)

private def Below (f : ℕ → ℕ → ℕ → ℕ → ℕ) (h : ℕ → ℕ → ℕ) : Prop :=
  ∀ g q u t, f g q u t≤h u t

private theorem carry {f : ℕ → ℕ → ℕ → ℕ → ℕ} {h : ℕ → ℕ → ℕ} (le : Below f h) (p k : ℕ) :
    Below (enrich f p k) (expand h p k) := by
  induction k with
  | zero => simpa [Below,enrich,expand] using le
  | succ k ih =>
    intro g q u t
    rw [enrich,expand]
    exact Nat.add_le_add (ih _ _ _ _) (le _ _ _ _)

/-- Keep exact denominators only when all prime factors are at most
79. A larger remaining prime gives the uniform estimate without using
the lengths of the exterior segments. -/
def check : List ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ) → (ℕ → ℕ → ℕ) → Bool
  | [],n,a,f,h => if n<83 then decide (f a 1 0 1≤71+extra a peaks) else fits 71 2 n 83 h
  | p::ps,n,a,f,h => (List.range (if n<p then 1 else if n<p*p then 2 else 10)).all fun j =>
    let u := n/p^j
    decide (u=0) || check ps u (a*p^j) (enrich f p j) (expand h p j)

private theorem checked {n a m : ℕ} {ps : List ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ} {h : ℕ → ℕ → ℕ}
    (ok : check ps n a f h=true) (good : Good f) (hg : PrimitiveWindow.Good h)
    (le : Below f h) (hi : n<1024) (pos : 0<m) (cap : m≤n)
    (primes : ∀ p∈ps,Nat.Prime p) (small : ∀ r, Nat.Prime r → r∣m → r∈ps ∨ 83≤r) :
    whole (a*m) m f ≤ 71+extra (a*m) peaks := by
  induction ps generalizing n a m f h with
  | nil =>
    have least (r) (hr : Nat.Prime r) (d : r∣m) : 83≤r := (small r hr d).resolve_left (by simp)
    rw [check] at ok
    split at ok
    · have one : m=1 := by
        by_contra ne
        have := least _ (Nat.minFac_prime ne) (Nat.minFac_dvd m)
        have := Nat.le_of_dvd pos (Nat.minFac_dvd m)
        omega
      simpa [one,whole] using (of_decide_eq_true ok)
    · have gross : whole (a*m) m f≤total m h := Finset.sum_le_sum fun _ _ => le _ _ _ _
      exact gross.trans ((paid ok hg (by decide) (by omega) pos cap least).trans (Nat.le_add_right ..))
  | cons p ps ih =>
    have pr := primes p (by simp)
    obtain ⟨j,d,free,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p pr.ne_one
    have md : d∣m := by rw [eq]; exact dvd_mul_left _ _
    have dp := Nat.pos_of_dvd_of_pos md pos
    have up : d≤n/p^j := (Nat.le_div_iff_mul_le (pow_pos pr.pos j)).mpr (by rwa [mul_comm,←eq])
    have fit : j<10 := by
      by_contra! bad
      have big := (Nat.pow_le_pow_left pr.two_le 10).trans (Nat.pow_le_pow_right pr.pos bad)
      have := Nat.le_mul_of_pos_right (p^j) dp
      norm_num at big
      omega
    have powcap := (Nat.le_mul_of_pos_right (p^j) dp).trans (eq ▸ cap : p^j*d≤n)
    have len : j<(if n<p then 1 else if n<p*p then 2 else 10) := by
      split_ifs with a b
      · by_contra! bad
        have := Nat.pow_le_pow_right pr.pos bad
        rw [pow_one] at this
        omega
      · by_contra! bad
        have := Nat.pow_le_pow_right pr.pos bad
        rw [pow_two] at this
        omega
      exact fit
    rw [check] at ok
    have test := List.all_eq_true.mp ok j (List.mem_range.mpr len)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at test
    have nextPrime (r) (hr : Nat.Prime r) (rd : r∣d) : r∈ps ∨ 83≤r := by
      have ne : r≠p := by rintro rfl; exact free rd
      simpa [ne] using small r hr (dvd_trans rd md)
    have next := ih (test.resolve_left (by omega)) (grow good _ _) (PrimitiveWindow.grow hg _ _) (carry le _ _)
      (lt_of_le_of_lt (Nat.div_le_self ..) hi) dp up (fun r hr => primes r (by simp [hr])) nextPrime
    rw [eq,←mul_assoc]
    exact (split_cost pr free _ j good).trans next

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem uniform {g : ℕ} (pos : 0<g) (cap : g≤948) :
    bill g ≤ 71+extra g peaks := by
  let h := DescentPrice.fee 5 0
  have ok : check [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79] 948 1 fee h=true := by decide +kernel
  have good : Good fee := by
    intro g q a b le t
    have more : price g q a≤price g q b := Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.sub_le_sub_right le _) _)) _
    unfold fee
    apply max_le_max
    · split_ifs <;> omega
    exact Nat.sub_le_sub_right (min_le_min (Nat.mul_le_mul_left 10 le) more) _
  have le : Below fee h := by
    intro g q u t
    unfold h fee DescentPrice.fee
    split_ifs <;> omega
  have small (r : ℕ) (hr : Nat.Prime r) (_ : r∣g) : r∈[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79] ∨ 83≤r := by
    by_cases h : 83≤r
    · exact Or.inr h
    left
    have test : ∀ i : Fin 83, i.val.Prime → i.val∈[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79] := by decide +kernel
    exact test ⟨r,by omega⟩ hr
  simpa only [one_mul,bill] using checked ok good (DescentPrice.monotone 5 0) le
    (by decide) pos cap (by decide) small

#print axioms uniform
end
end JSP233.ChainCost
