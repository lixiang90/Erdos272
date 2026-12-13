module

public import Erdos272.Counting.N850.ChainRates

@[expose] public section
namespace JSP233.ChainTrace
open PrimitiveWindow (paid_sites)
open DescentTrace (segment)
open ChainCost (room fee bill nonprim)
open ReachCost (whole)
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1500000 in
private theorem per_denom {g q : ℕ} {x y : ℤ} {A : Finset (Finset ℤ)} {W : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (xl : 1≤x) (yr : y≤949)
    (sub : ∀ S∈A,S⊆W) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T)) (qg : q∣g) :
    (∑ S∈A,cost x y g q S) ≤ (PrimitiveWindow.sites x g q (segment x y W)).card+
      (outside x y g q W).card+fee g q q.primeFactors.card q.totient := by
  classical
  let fail (p : ℕ) (b : Bool) := A.filter (fun S => Break x y S (g/q*p) p b)
  let lost := A.filter (fun S => Fault x y g S (g/q))
  let val (p : ℕ) (b : Bool) := ∑ S∈fail p b,count x y (g/q*p) S b
  let f (p : ℕ) := val p true + val p false
  have sum : (∑ S∈A,cost x y g q S) = lost.card*5+(∑ p∈q.primeFactors,f p) := by
    unfold cost
    rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Finset.sum_comm]
    apply congrArg (lost.card*5+·)
    apply Finset.sum_congr rfl
    intro p _
    unfold paid
    rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
  rw [sum]
  have low : lost.card≤1 := by
    apply Finset.card_le_one.mpr
    intro S hs T ht
    obtain ⟨s,a⟩ := Finset.mem_filter.mp hs
    obtain ⟨r,b⟩ := Finset.mem_filter.mp ht
    by_contra ne
    exact unique_fault gap gp (Finset.mem_inter.mpr ⟨left S s,left T r⟩)
      (Finset.mem_inter.mpr ⟨right S s,right T r⟩) a b (pair S s T r ne)
  have single (p) (hp : p∈q.primeFactors) (b : Bool) :
      val p b=0 ∨ ∃ S∈A,val p b=count x y (g/q*p) S b := by
    have div : g/q*p∣g := (Nat.mul_dvd_mul_left (g/q) (Nat.dvd_of_mem_primeFactors hp)).trans
      (dvd_of_eq (Nat.div_mul_cancel qg))
    by_cases ne : (fail p b).Nonempty
    swap
    · exact Or.inl (by simp [val,Finset.not_nonempty_iff_eq_empty.mp ne])
    obtain ⟨S,hs⟩ := ne
    obtain ⟨s,a⟩ := Finset.mem_filter.mp hs
    refine Or.inr ⟨S,s,?_⟩
    apply Finset.sum_eq_single_of_mem S hs
    intro T ht diff
    obtain ⟨r,c⟩ := Finset.mem_filter.mp ht
    exact False.elim (unique_break gap gp (Finset.mem_inter.mpr ⟨left S s,left T r⟩)
      div (dvd_mul_left _ _) a c (pair S s T r diff.symm))
  have cap (p) (hp : p∈q.primeFactors) : f p≤room g q p := by
    apply space (f:=val p) gap gp xl yr qg hp
    intro b
    rcases single p hp b with zero|⟨S,_,eq⟩
    · rw [zero]; exact Nat.zero_le _
    rw [eq];exact slots
  have primitive (hp : 2∈q.primeFactors) : f 2≤2*nonprim (q/2)+(outside x y g q W).card := by
    have one (b) : val 2 b≤nonprim (q/2)+(flank x y g q W b).card := by
      rcases single 2 hp b with zero|⟨S,h,eq⟩
      · rw [zero]; exact Nat.zero_le _
      rw [eq]
      exact paid_flank gap gp qg (Nat.dvd_of_mem_primeFactors hp) (sub S h)
    have := one true
    have := one false
    have := both x y g q W
    unfold f
    omega
  by_cases ne : ∃ p∈q.primeFactors,∃ b,(fail p b).Nonempty
  swap
  · have zero (p) (hp : p∈q.primeFactors) : f p=0 := by
      have emp (b) : fail p b=∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => ne ⟨p,hp,b,h⟩)
      simp [f,val,emp]
    rw [Finset.sum_eq_zero zero]
    unfold fee
    by_cases two : ¬2∣(g/q) ∧ 2≤q.primeFactors.card
    · rw [ite_eq_left two]; omega
    have empty : lost=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro S hs
      have h := (Finset.mem_filter.mp hs).2
      exact two ⟨h.1,composite gp qg h⟩
    rw [empty,Finset.card_empty]
    omega
  obtain ⟨p,hp,b,S,hs⟩ := ne
  obtain ⟨mem,mid,_⟩ := Finset.mem_filter.mp hs
  rw [Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos] at mid
  have none : lost=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨m,absent⟩ := Finset.mem_filter.mp ht
    have neq : T≠S := by
      rintro rfl
      obtain ⟨k,no,_⟩ := absent.2
      exact no (mid.mono (dvd_mul_left _ _))
    exact incompatible gap gp (Finset.mem_inter.mpr ⟨left T m,left S mem⟩)
      (Finset.mem_inter.mpr ⟨right T m,right S mem⟩) absent mid (pair T m S mem neq)
  have pts := paid_sites (W:=segment x y W) gap gp qg (fun w l u m =>
    Finset.mem_filter.mpr ⟨sub S mem (mid w l u m),by omega⟩)
  rw [none,Finset.card_empty]
  have bound := price_cap (Nat.pos_of_dvd_of_pos qg gp) cap primitive
  unfold fee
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
end JSP233.ChainTrace
