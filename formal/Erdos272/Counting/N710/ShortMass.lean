module

public import Erdos272.Counting.N710.ShortRates

@[expose] public section
namespace JSP233.ShortTrace
open FlankTrace
open PrimitiveWindow (paid_sites)
open DescentTrace (segment)
open FlankCost (nonprim)
open ShortCost (room fee bill scale)
open ReachCost (whole)
open ChainTrace (allocation Fault cost paid count unique_fault composite incompatible)
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1500000 in
private theorem per_denom {n g q : ℕ} {x y : ℤ} {A : Finset (Finset ℤ)} {W : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (xl : 1≤x) (yr : y≤n) (small : W⊆Ground n)
    (sub : ∀ S∈A,S⊆W) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T)) (qg : q∣g) :
    (∑ S∈A,cost x y g q S) ≤ (PrimitiveWindow.sites x g q (middle x y W)).card+
      ((outside x y g q 2 W).card+(outside x y g q 3 W).card)+fee n g q q.primeFactors.card q.totient := by
  classical
  let fail (p : ℕ) (b : Bool) := A.filter (fun S => Break x y S (g/q*p) p b)
  let lost := A.filter (fun S => Fault x y g S (g/q))
  let val (p : ℕ) (b : Bool) := ∑ S∈fail p b,count x y (g/q*p) S b
  let f (p : ℕ) := val p true + val p false
  have sum : (∑ S∈A,cost x y g q S) = lost.card*5+(∑ p∈q.primeFactors,f p) := by
    unfold ChainTrace.cost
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
  have cap (p) (hp : p∈q.primeFactors) : f p≤room n g q p := by
    apply space (f:=val p) gap gp xl yr qg hp
    intro b
    rcases single p hp b with zero|⟨S,h,eq⟩
    · rw [zero]; exact Nat.zero_le _
    rw [eq]
    exact slots gap gp ((Nat.mul_dvd_mul_left (g/q) (Nat.dvd_of_mem_primeFactors hp)).trans
      (dvd_of_eq (Nat.div_mul_cancel qg))) ((sub S h).trans small)
  have primitive (p) (hp : p∈q.primeFactors) (use : p=2 ∨ ¬2∣(g/q)) :
      f p≤2*nonprim (q/p)+(outside x y g q p W).card := by
    have one (b) : val p b≤nonprim (q/p)+(flank x y g q p W b).card := by
      rcases single p hp b with zero|⟨S,h,eq⟩
      · rw [zero]; exact Nat.zero_le _
      rw [eq]
      exact paid_flank gap gp qg (Nat.dvd_of_mem_primeFactors hp) use (sub S h)
    have := one true
    have := one false
    have := both x y g q p W
    unfold f
    omega
  have reduced (hp : 2∈q.primeFactors) :
      f 2 ≤ room n g q 2 / scale q + (outside x y g q 2 W).card := by
    have one (b) : val 2 b ≤ val 2 b / scale q + (flank x y g q 2 W b).card := by
      rcases single 2 hp b with zero|⟨S,h,eq⟩
      · rw [zero]; exact Nat.zero_le _
      rw [eq]
      exact scaled gap gp qg (Nat.dvd_of_mem_primeFactors hp) (sub S h)
    have join : val 2 true / scale q + val 2 false / scale q ≤ room n g q 2 / scale q :=
      Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right (cap 2 hp))
    have a := one true
    have b := one false
    have d := both x y g q 2 W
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
  have large := (Nat.prime_of_mem_primeFactors hp).two_le.trans (Nat.le_of_dvd
    (Nat.pos_of_dvd_of_pos qg gp) (Nat.dvd_of_mem_primeFactors hp))
  have pts := internal (W:=W) gap gp qg large (fun w l u m =>
    Finset.mem_filter.mpr ⟨sub S mem (mid w l u m),by omega⟩)
  rw [none,Finset.card_empty]
  have bound := price_cap (Nat.pos_of_dvd_of_pos qg gp) cap
    (fun h => primitive 2 h (.inl rfl)) reduced (fun odd h => primitive 3 h (.inr odd))
  unfold fee
  omega

theorem occupied {n g : ℕ} (hi : n≤949) {x y : ℤ} {A : Finset (Finset ℤ)} {W : Finset ℤ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (xl : 1≤x) (yr : y≤n) (small : W⊆Ground n)
    (sub : ∀ S∈A,S⊆W) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T)) (hx : x∈W) (hy : y∈W)
    (seen : ∀ S∈A,∀ z∈S,∃ d, Contains x y g S d ∧ (d:ℤ)∣z-x ∧ Reach x z d S) :
    (∑ S∈A,min 5 (Defect S))+2≤W.card+bill n g := by
  have part := Finset.sum_le_sum (fun S hs => allocation gap gp ((sub S hs).trans
    (show W⊆Ground 949 from fun z h => (mem_ground _ _).mpr (by
      have := (mem_ground _ _).mp (small h); omega))) (left S hs) (seen S hs))
  rw [Finset.sum_comm] at part
  have all := Finset.sum_le_sum (s:=g.divisors) fun _ h =>
    per_denom gap gp xl yr small sub left right pair (Nat.dvd_of_mem_divisors h)
  rw [Finset.sum_add_distrib] at all
  have := distinct gap gp hx hy
  unfold bill whole
  omega

#print axioms occupied
end
end JSP233.ShortTrace
