module

public import Erdos272.Graded.N318.GradeTrioMass
import all Erdos272.Graded.N365.GradeBelowDual

@[expose] public section
namespace JSP233.GradeTrio
open StarCompletion GradeWindow GradeMass GradeBlock GradePacking GradeRelay
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open GradeBelow (cost pairCost)
open GradeArcs (combined)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {N m v p q a b : ℕ} {F A : Finset (Finset ℤ)} {c : ℤ} {P Q T J K : Finset ℤ}

def base (n m b : ℕ) := cost n 1 m+cost n (b-1) (m-1)

private theorem exactCost (small : p≤N) (q : ℕ) :
    cost N p q+p.choose 2*q=p*(q*(N+20)+121) := by
  apply Nat.sub_add_cancel
  have h : p.choose 2≤p*(N+20) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (by omega))
  exact (Nat.mul_le_mul_right q h).trans (by rw [Nat.mul_assoc,Nat.mul_comm (N+20)];gcongr;omega)

/-- The largest split cost occurs at a singleton intersection. -/
theorem endpoint {j : ℕ} (mn : 2*m≤N) (bm : b≤m) (pos : 1≤j) (lt : j<b) :
    cost N j m+pairCost N b m j≤base N m b := by
  let k := j-1
  let y := b-j
  let z := m-j
  have h₁ := exactCost (by omega : k+1≤N) (k+1+z)
  have h₂ := exactCost (by omega : y≤N) z
  have h₃ := exactCost (by omega : k+y≤N) (k+z)
  have h₄ := exactCost (by omega : 1≤N) (k+1+z)
  have sum : (k+y).choose 2=k.choose 2+y.choose 2+k*y := by
    clear * - y k
    induction y with
    | zero => simp
    | succ i ih =>
      rw [←Nat.add_assoc,Nat.choose_succ_succ,Nat.choose_succ_succ i 1,ih]
      simp only [Nat.choose_one_right]
      ring
  rw [sum] at h₃
  rw [Nat.choose_succ_succ,Nat.choose_one_right] at h₁
  rw [Nat.choose_eq_zero_of_lt (by decide : 1<2)] at h₄
  have d : y.choose 2≤(y-1)*(N+20-(k+1+z)) := by
    rw [Nat.choose_two_right,Nat.mul_comm y]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (by omega))
  have ab : (y-1)*(N+20)=(y-1)*(k+1+z)+(y-1)*(N+20-(k+1+z)) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le (by omega)]
  have e : y.choose 2+(y-1)*(k+1+z)≤(y-1)*(N+20) := by
    rw [ab]
    omega
  have f := Nat.mul_le_mul_left k e
  have g : 1+(y-1)=y := by omega
  have x : b-1=k+y := by omega
  have w : m-1=k+z := by omega
  unfold base pairCost
  rw [x,w,show b-j=y from rfl,show m-j=z from rfl,show j=k+1 by omega,show m=k+1+z by omega]
  nlinarith only [h₁,h₂,h₃,h₄,f,congrArg (fun a => k*a*(N+20)) g,
    congrArg (fun a => k*a*(k+1+z)) g,Nat.zero_le (k.choose 2),Nat.zero_le (k*y)]

theorem plain (hi : N≤399) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hp : P∈F) (ne : P.Nonempty) (len : P.card≤b) (bm : b≤m) (mn : 2*m≤N) :
    mass F≤base N m b := by
  refine (GradeBelow.simple hi law cut hp ne len bm).trans (Finset.sup_le fun j hj => ?_)
  exact endpoint mn bm (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2

/-- A second short crooked member saves at least one full column. -/
theorem second (hi : N≤399) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (bm : b≤m) (mn : 2*m≤N)
    (one : (before F (b+1)).Nonempty) (many : 1<(before F m).card) :
    mass F≤base N m b-(N+20) := by
  obtain ⟨P,hP⟩ := one
  obtain ⟨Q,hQ,ne⟩ := Finset.exists_mem_ne many P
  obtain ⟨hp,a⟩ := Finset.mem_filter.mp hP
  obtain ⟨hq,cq⟩ := Finset.mem_filter.mp hQ
  obtain ⟨f,ap⟩ := Finset.mem_filter.mp hp
  obtain ⟨g,aq⟩ := Finset.mem_filter.mp hq
  let j := (P∩Q).card
  have lt : j<b := lt_of_lt_of_le (proper law hp hq ne.symm) (by omega)
  have pos : 1≤j := Finset.card_pos.mpr (isAP_nonempty (law.2 _ f _ g ne.symm))
  have hit := isAP_nonempty (law.2 _ f _ g ne.symm)
  have bill := GradeArcs.unionCost hi (by omega) law cut
    (exact_cover law f (hit.mono Finset.inter_subset_left))
    (exact_cover law g (hit.mono Finset.inter_subset_right)) (by omega : P.card≤b)
    (by omega : Q.card≤m-1) (by omega)
  have prev := endpoint mn bm pos lt
  have step : cost N (b-j) (m-1-j)+(N+20)≤cost N (b-j) (m-j) := by
    let r := b-j
    let t := m-1-j
    have h := exactCost (by omega : r≤N) t
    have h' := exactCost (by omega : r≤N) (t+1)
    have e : r.choose 2≤(r-1)*(N+20) := by
      rw [Nat.choose_two_right,Nat.mul_comm r]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (by omega))
    have d := congrArg (fun a => a*(N+20)) (show 1+(r-1)=r by omega)
    rw [show m-j=t+1 by omega]
    change cost N r t+(N+20)≤cost N r (t+1)
    nlinarith only [h,h',d,e]
  unfold combined pairCost at bill
  unfold pairCost at prev
  unfold j at step prev
  omega

end JSP233.GradeTrio
