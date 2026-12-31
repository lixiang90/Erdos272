module

public import Erdos272.Graded.N290.GradeZoneFill

@[expose] public section
namespace JSP233.GradeZone
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open GradeCorner (Clamped endpoints)
open SourceBridge208 FarCapacity112 FirstSparseCut20258
open GradeFour (four hitPrice)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n t m r : ℕ} {F A : Finset (Finset ℤ)} {c x y : ℤ} {I J S : Finset ℤ}

open CenterFill
open GradeSquare (span spread bound inner fill Filled count)

noncomputable def pool (F : Finset (Finset ℤ)) (n k : ℕ) :=
  (Finset.range ((n+1)^2+1)).filter fun j => Filled F n k j ∧ (j=0 ∨ Extension F n j)

theorem starts (F : Finset (Finset ℤ)) (n k : ℕ) :
    (pool F n k).Nonempty :=
  ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inl rfl,Or.inl rfl⟩⟩

noncomputable def bank (F : Finset (Finset ℤ)) (n k : ℕ) :=
  (pool F n k).max' (starts F n k)

theorem available (law : Legal (Ground n) F) (k : ℕ) :
    Filled F n k (bank F n k) ∧ Extension F n (bank F n k) := by
  obtain ⟨h,z⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ (starts F n k))).2
  refine ⟨h,?_⟩
  rcases z with e|g
  · rw [show bank F n k=0 from e]
    exact ⟨F,law,le_rfl,fun _ => rfl⟩
  exact g

variable {k z Y w h : ℕ} {T : Finset ℤ} {u : ℤ}

/-- The shortfall caused by moving from Y to its upper bound z is paid
only once, at the price of one missing interval per r units of mass. -/
theorem earned (hi : n≤317) (law : Legal (Ground n) F)
    (cut : Cut n F m u T) (fit : 2*t+r≤n)
    (many : 4*(t*(n+1-t))+(n+1-2*t-r)^2<4*(StepAP F 1).card)
    (cheap : 2*m≤r) (pos : 0<r)
    (small : Y≤four F) (obs : Y≤z) (pay : h≤r*w) (k : ℕ) :
    h*count n k m t r z≤h*bank F n k+w*(z-Y) := by
  obtain ⟨c,cm,root⟩ := common_root law (Finset.card_pos.mp
    (show 0<(StepAP F 1).card by omega))
  obtain ⟨I,i,J,j,cov,len⟩ := spread law cm root fit many
  have cap := bound hi law cut root i j cov len cheap small obs
  let a := (inner F c t).card
  let b := 1+core (n-1) k
  let v := (t+1)^2
  let g := v-(a+b)
  have inside : g≤bank F n k := by
    by_cases zero : g=0
    · omega
    apply Finset.le_max'
    have limit : g≤(n+1)^2 := (Nat.sub_le ..).trans (Nat.pow_le_pow_left (by omega : t+1≤n+1) 2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      fill law root i (cov.trans Finset.inter_subset_left) (by dsimp [g,v,a,b] at zero ⊢;omega),
      Or.inr (complete (k:=k) law root i (cov.trans Finset.inter_subset_left)
        (by dsimp [g,v,a,b] at zero ⊢;omega))⟩
  have area : 4*r*(v-b)≤4*r*(bank F n k+a) :=
    Nat.mul_le_mul_left _ (by unfold g at inside;omega)
  rw [Nat.mul_add] at area
  have slack := Nat.div_mul_le_self (4*r*(v-b)+4*z-ceiling4 (2*t+2) r (hitPrice n m) m z) (4*r)
  have mass : 4*r*count n k m t r z≤4*r*bank F n k+4*(z-Y) := by
    rw [Nat.mul_comm] at slack
    change 4*r*a+4*Y≤_ at cap
    change 4*r*((4*r*(v-b)+4*z-ceiling4 (2*t+2) r (hitPrice n m) m z)/(4*r))≤_
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*r by omega)
  nlinarith only [Nat.mul_le_mul_left h mass,Nat.mul_le_mul_right (4*(z-Y)) pay]

end JSP233.GradeZone
