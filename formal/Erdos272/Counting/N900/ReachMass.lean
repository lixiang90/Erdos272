module

public import Erdos272.Counting.N900.ReachSites

@[expose] public section
namespace JSP233.ReachTrace
open PrimitiveWindow (paid_sites)
open DescentTrace (missing_composite outside segment distinct beyond)
open ReachCost (room fee bill whole)
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem incompatible {x y : ℤ} {S T : Finset ℤ} {g h : ℕ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (hx : x∈S∩T) (hy : y∈S∩T)
    (absent : Missing x y g S h) (full : Reach x y h T) (ap : IsAP (S∩T)) : False := by
  obtain ⟨no,d,e,D,E,rfl⟩ := absent
  obtain ⟨_,_,lattice⟩ := actual_step ap
  have div {u : ℕ} (inc : Contains x y g S u) (du : Nat.gcd d e∣u) : Step (S∩T)∣u := by
    apply step_dvd gap gp lattice hx inc.1
    intro w l r m
    exact Finset.mem_inter.mpr ⟨inc.2 w l r m,full.mono du w l r m⟩
  have step := Nat.dvd_gcd (div D (Nat.gcd_dvd_left d e)) (div E (Nat.gcd_dvd_right d e))
  apply no
  intro w l r m
  exact (Finset.mem_inter.mp ((fill lattice hx hy).mono step w l r m)).1

private theorem space {x y : ℤ} {g q p : ℕ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (left : 1≤x) (right : y≤949)
    (qg : q∣g) (hp : p∈q.primeFactors) :
    count x y (g/q*p) true+count x y (g/q*p) false≤room g q := by
  let t := g/q*p
  have pos : 0<g/q := Nat.div_pos (Nat.le_of_dvd gp qg) (Nat.pos_of_dvd_of_pos qg gp)
  have step : g/q*2≤t := Nat.mul_le_mul_left _ (Nat.prime_of_mem_primeFactors hp).two_le
  have low (b) : count x y t b*(g/q*2)≤length x y b :=
    (Nat.mul_le_mul (min_le_right ..) step).trans (Nat.div_mul_le_self ..)
  apply (Nat.le_div_iff_mul_le (by omega : 0<g/q*2)).mpr
  rw [Nat.add_mul]
  apply (Nat.add_le_add (low true) (low false)).trans
  simp only [length,ite_true,Bool.false_eq_true,ite_false]
  omega

set_option maxHeartbeats 1500000 in
private theorem per_denom {g q : ℕ} {x y : ℤ} {A : Finset (Finset ℤ)} {W : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (xl : 1≤x) (yr : y≤949)
    (sub : ∀ S∈A,S⊆W) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T)) (qg : q∣g) :
    (∑ S∈A,cost x y g q S) ≤ (PrimitiveWindow.sites x g q (segment x y W)).card+
      (outside x y g q W).card+fee g q q.primeFactors.card q.totient := by
  classical
  let fail (p : ℕ) (b : Bool) := A.filter (fun S => Break x y S (g/q*p) p b)
  let lost := A.filter (fun S => Missing x y g S (g/q))
  let val (p : ℕ) (b : Bool) := (fail p b).card*count x y (g/q*p) b
  let f (p : ℕ) := val p true + val p false
  have sum : (∑ S∈A,cost x y g q S) = lost.card*5+(∑ p∈q.primeFactors,f p) := by
    unfold cost
    rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Finset.sum_comm]
    apply congrArg (lost.card*5+·)
    apply Finset.sum_congr rfl
    intro p _
    unfold paid
    rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,
      Finset.sum_const,smul_eq_mul,smul_eq_mul]
  rw [sum]
  have low : lost.card≤1 := by
    apply Finset.card_le_one.mpr
    intro S hs T ht
    obtain ⟨s,a⟩ := Finset.mem_filter.mp hs
    obtain ⟨r,b⟩ := Finset.mem_filter.mp ht
    by_contra ne
    exact unique_missing gap gp (Finset.mem_inter.mpr ⟨left S s,left T r⟩)
      (Finset.mem_inter.mpr ⟨right S s,right T r⟩) a b (pair S s T r ne)
  have point (p) (hp : p∈q.primeFactors) : f p≤10 ∧ f p≤room g q ∧
      (p=2 → f p+2≤10+(outside x y g q W).card) := by
    have div : g/q*p∣g := (Nat.mul_dvd_mul_left (g/q) (Nat.dvd_of_mem_primeFactors hp)).trans
      (dvd_of_eq (Nat.div_mul_cancel qg))
    have one (side) : (fail p side).card≤1 := by
      apply Finset.card_le_one.mpr
      intro S hs T ht
      obtain ⟨s,a⟩ := Finset.mem_filter.mp hs
      obtain ⟨r,b⟩ := Finset.mem_filter.mp ht
      by_contra ne
      exact unique_break gap gp (Finset.mem_inter.mpr ⟨left S s,left T r⟩)
        div (dvd_mul_left _ _) a b (pair S s T r ne)
    have le (b) : val p b≤count x y (g/q*p) b :=
      (Nat.mul_le_mul_right _ (one b)).trans_eq (one_mul _)
    have five (b) : val p b≤5 := (le b).trans (min_le_left ..)
    have cap : f p≤10 := Nat.add_le_add (five true) (five false)
    refine ⟨cap,(Nat.add_le_add (le true) (le false)).trans (space gap gp xl yr qg hp),?_⟩
    rintro rfl
    let H := outside x y g q W
    have pos : 0<g/q := Nat.div_pos (Nat.le_of_dvd gp qg) (Nat.pos_of_dvd_of_pos qg gp)
    by_cases yes : (fail 2 true).Nonempty
    swap
    · have zero : val 2 true=0 := by simp [val,Finset.not_nonempty_iff_eq_empty.mp yes]
      unfold f
      have := five false
      omega
    by_cases no : (fail 2 false).Nonempty
    swap
    · have zero : val 2 false=0 := by simp [val,Finset.not_nonempty_iff_eq_empty.mp no]
      unfold f
      have := five true
      omega
    obtain ⟨S,hs⟩ := yes
    obtain ⟨T,ht⟩ := no
    obtain ⟨mem,br⟩ := Finset.mem_filter.mp hs
    obtain ⟨inc,test⟩ := Finset.mem_filter.mp ht
    have hi : y+↑(g/q*2)∈H := Finset.mem_filter.mpr ⟨sub S mem (beyond gap gp div br),Or.inr rfl⟩
    have lo : x-↑(g/q*2)∈H := Finset.mem_filter.mpr ⟨sub T inc (beyond gap gp div test),Or.inl rfl⟩
    exact Nat.add_le_add cap (Finset.one_lt_card.mpr ⟨_,lo,_,hi,by omega⟩)
  have high (D : Finset ℕ) (inc : D⊆q.primeFactors) : (∑ p∈D,f p)≤10*D.card := by
    rw [Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => (point p (inc hp)).1
  by_cases ne : ∃ p∈q.primeFactors,∃ b,(fail p b).Nonempty
  swap
  · have zero (p) (hp : p∈q.primeFactors) : f p=0 := by
      have emp (b) : fail p b=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => ne ⟨p,hp,b,h⟩)
      simp [f,val,emp]
    rw [Finset.sum_eq_zero zero]
    unfold fee
    by_cases two : 2≤q.primeFactors.card
    · rw [ite_eq_left two]; omega
    have empty : lost=∅ := Finset.eq_empty_of_forall_notMem (fun S hs =>
      two (missing_composite gp qg (Finset.mem_filter.mp hs).2))
    rw [empty,Finset.card_empty]
    omega
  obtain ⟨p,hp,b,S,hs⟩ := ne
  obtain ⟨mem,mid,_⟩ := Finset.mem_filter.mp hs
  rw [Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos] at mid
  have none : lost=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨m,absent⟩ := Finset.mem_filter.mp ht
    have neq : T≠S := fun eq => absent.1 (eq.symm ▸ mid)
    exact incompatible gap gp (Finset.mem_inter.mpr ⟨left T m,left S mem⟩)
      (Finset.mem_inter.mpr ⟨right T m,right S mem⟩) absent mid (pair T m S mem neq)
  have pts := paid_sites (W:=segment x y W) gap gp qg (fun w l u m =>
    Finset.mem_filter.mpr ⟨sub S mem (mid w l u m),by omega⟩)
  rw [none,Finset.card_empty]
  have small : (∑ p∈q.primeFactors,f p)≤room g q*q.primeFactors.card := by
    rw [Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => (point p hp).2.1
  unfold fee
  by_cases even : 2∣q
  · have two : 2∈q.primeFactors := Nat.mem_primeFactors.mpr
      ⟨by decide,even,(Nat.pos_of_dvd_of_pos qg gp).ne'⟩
    have rem := high _ (Finset.erase_subset 2 q.primeFactors)
    rw [Finset.card_erase_of_mem two] at rem
    have a := (point 2 two).2.2 rfl
    have c := Finset.sum_erase_add _ f two
    have := Finset.card_pos.mpr (show q.primeFactors.Nonempty from ⟨2,two⟩)
    rw [ite_eq_left even]
    omega
  rw [ite_eq_right even]
  have := high _ (Finset.Subset.refl _)
  omega

theorem occupied {g : ℕ} {x y : ℤ} {A : Finset (Finset ℤ)} {W : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (xl : 1≤x) (yr : y≤949) (small : W⊆Ground 949)
    (sub : ∀ S∈A,S⊆W) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T))
    (seen : ∀ S∈A,∀ z∈S,∃ d, Contains x y g S d ∧ (d:ℤ)∣z-x ∧ Reach x z d S) :
    (∑ S∈A,min 5 (Defect S))≤W.card+bill g := by
  apply (Finset.sum_le_sum (fun S hs => allocation gap gp ((sub S hs).trans small)
    (left S hs) (seen S hs))).trans
  rw [Finset.sum_comm]
  apply le_trans _ (Nat.add_le_add_right (distinct gap gp W) (bill g))
  unfold bill whole
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ h => per_denom gap gp xl yr sub left right pair (Nat.dvd_of_mem_divisors h)

#print axioms occupied
end
end JSP233.ReachTrace
