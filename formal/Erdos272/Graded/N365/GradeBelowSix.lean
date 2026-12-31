module

public import Erdos272.Graded.N365.GradeBelowHits
import all Erdos272.Graded.N400.GradeLight

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 IntrinsicTriples208
open GradeWindow GradeMass GradeFresh FirstSparseCut20258
open CenterFill (fits grid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

private def boxes (n : ℕ) := (List.range' 2 3).all fun j =>
  (List.range' 1 (j-1)).all fun k => decide
    (k*DegreeBudget n 6+rest n j 6 k+rest n 6 6 j≤27*(n-2)-86)

private def fee (n : ℕ) :=
  max (PrefixCost.ordinary (n-41) 6 6+36) (ceiling n 6 6+6*n)

private def panel (n : ℕ) : Bool :=
  let h := 83*n/100
  decide (21*(n-2)≤quota n ∧ fits n n 5 h 0 ((h-4)*(26*(n-2))+h*120) ∧
    cleared n 6 5 7 (5*n/3) (fee n) ∧ boxes n=true ∧
    fits n n 5 h 0 ((h-6)*(27*(n-2)-86)))

private theorem paid6 (lo : 290≤N) (hi : N≤309) : panel N=true := by
  have ok : (List.range' 290 20).all panel=true := by
    iterate 4 (apply GradeRange.chunk 4; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨lo,by omega⟩)

theorem floor_sum {A : Finset (Finset ℤ)} {s p : ℕ} (hi : N≤399)
    (law : Legal (Ground N) F) (sub : A⊆CrookedMembers F)
    (least : ∀ S∈F,s≤S.card) (lo : 4≤s) (top : s≤549) (rate : p≤UniformNumeric84364.value s) :
    p*A.card≤GradeFresh.used A := by
  have each (S) (hs : S∈A) : p≤(Pool S).card := by
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp (sub hs)
    exact UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S mem) out lo top (least S mem) rate
  simpa only [GradeFresh.used,Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card]
    using Finset.sum_le_sum each

/-- Even with a member of size five we may use the length-six shadow.
All short APs pass through a common point, so at most 120 are lost. -/
private theorem five {h : ℕ} (lo : 290≤N) (hi : N≤309) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 6 c T)
    (least : ∀ S∈F,5≤S.card) (cap : (CrookedMembers F).card≤26*(N-2))
    (rate : (N+1)/2≤h) (ok : fits N N 5 h 0 ((h-4)*(26*(N-2))+h*120)) : False := by
  obtain ⟨x,hx,common⟩ := GradeFresh.common (by omega) (by omega) law bad
  obtain ⟨Q,hq,out,sm⟩ := cut.crooked x hx
  have bill := trim (d:=5) (by omega) law (show 0+(N+1)/2≤h by omega)
    (fun S hs len => common S hs (by unfold initial; split_ifs <;> omega))
    (Finset.mem_filter.mp hq).1 out
  rw [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,
    show (∑ i∈Finset.range (5+1),i.choose 2)=20 by decide] at bill
  have floors := floor_sum (by omega) law (Finset.Subset.refl _) least
    (by decide) (by decide) (by decide : 4≤UniformNumeric84364.value 5)
  have enough := Nat.mul_le_mul_left (h-4) cap
  have short := Nat.mul_le_mul_left h (show Q.card*20≤120 by omega)
  have add : (h-4)*(CrookedMembers F).card+4*(CrookedMembers F).card=h*(CrookedMembers F).card :=
    by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : 4≤h)]
  unfold fits at ok
  rw [B,Nat.choose_two_right] at bad
  have force := Nat.mul_lt_mul_of_pos_left bad (by omega : 0<h)
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at bill ok force
  omega

/-- A sparse six-layer pays from the defect mass. A dense one has a
partially intersecting third transversal and loses at least 86 places. -/
theorem cut6 (lo : 290≤N) (hi : N≤309) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 6 c T) : False := by
  have tests := paid6 lo hi
  unfold panel at tests
  obtain ⟨early,mid,light,check,full⟩ := of_decide_eq_true tests
  obtain ⟨P,hp,two,small,least⟩ := GradeWeight.minimum law bad cut
  have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : 6+1≤N) law hp
    (Finset.card_pos.mp (by omega)) cut.crooked
  by_cases short : P.card≤4
  · have few := cap.trans (Nat.mul_le_mul_right _ (show (6-1)*P.card+1≤21 by omega))
    exact (total35 (by omega) (by omega) law bad).not_ge
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans (few.trans early))
  by_cases next : P.card≤5
  · exact five lo hi law bad cut (fun S hs => by have := least S hs; omega)
      (cap.trans (Nat.mul_le_mul_right _ (by omega))) (by omega : (N+1)/2≤83*N/100) mid
  have six : ∀ S∈F,6≤S.card := fun S hs => by have := least S hs; omega
  have large : 6*N<(before F 7).card := by
    by_contra! few
    have need := pressure (by omega) law bad cut (k:=5) (l:=7) (m:=6)
      (fun S hs => six S hs) (by decide) (by decide) light
    apply need.not_ge
    rcases le_or_gt (before F 7).card 36 with tiny|many
    · have cost := (lowRate (by omega : 62≤N) (by omega) (by decide : 6≤9)).simple
        law cut hp two small le_rfl
      exact (Nat.add_le_add cost tiny).trans (le_max_left ..)
    have cost := crowded (s:=6) (by omega) (by omega) (by decide) (by decide)
      law cut le_rfl (by simpa using many)
    exact (Nat.add_le_add cost few).trans (le_max_right ..)
  obtain ⟨j,k,jl,jh,kl,kh,upper⟩ := dense (by omega) law cut (by decide) large
  have t := List.all_eq_true.mp check j (List.mem_range'_1.mpr ⟨jl,by omega⟩)
  have bound := upper.trans (of_decide_eq_true (List.all_eq_true.mp t k
    (List.mem_range'_1.mpr ⟨kl,by omega⟩)))
  apply bad.not_ge
  apply CenterFill.upper le_rfl le_rfl (by omega) law full (fun hs _ => six _ hs) (by omega)
  intro A sub
  have paid := floor_sum (by omega) law sub six (by decide) (by decide)
    (by decide : 6≤UniformNumeric84364.value 6)
  have more := Nat.mul_le_mul_left (83*N/100-6) ((Finset.card_le_card sub).trans bound)
  have eq : (83*N/100-6)*A.card+6*A.card=83*N/100*A.card := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : 6≤83*N/100)]
  unfold GradeFresh.used at paid
  rw [Nat.zero_mul,Nat.add_zero]
  omega

end JSP233.GradeBelow
