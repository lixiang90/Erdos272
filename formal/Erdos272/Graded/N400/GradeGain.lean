module

public import Erdos272.Graded.N400.GradeUniform
public import Erdos272.Graded.N400.GradeClusters
import all Erdos272.Graded.N400.GradeUniform

@[expose] public section
namespace JSP233.GradeBlock
open StarCompletion GradeWindow GradeMass GradePacking
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

variable {N m s d : ℕ} {F A : Finset (Finset ℤ)} {c x y : ℤ} {P Q T J K : Finset ℤ}

/-- In both the class split and the two-core estimate the two remaining
parts save at least x+y-1 units of the leading coefficient. Keep this
saving after paying the exact cubic correction. -/
private theorem gain {x y a : ℕ} (flat : 2*(x+y)≤N) (b : x*y≤a) (c : x+y-1≤a) :
    loss (x+y)+(x+y-1)*(2*(N+41)-(3*(x+y)+4)) ≤
      loss x+loss y+2*(N+41)*a := by
  have small : 3*(x+y)+4≤2*(N+41) := by omega
  have e := Nat.mul_le_mul_right (3*(x+y)+4) b
  have f := Nat.mul_le_mul_right (2*(N+41)-(3*(x+y)+4)) c
  have g := congrArg (fun z => a*z) (Nat.sub_add_cancel small)
  unfold loss
  nlinarith only [e,f,g]

/-- If the price index n is small, the two exceptional pair fees
leave 318-(n+41) unpaid. Keep that difference once. -/
def Cheap (n m z : ℕ) : Prop :=
  2*z+loss (m-3)+(m-4)*(2*(n+41)-(3*(m-3)+4)) ≤
    2*((m-1)*(m-1)+2)*(n+41)+636*m+2*(277-n)

private theorem split_save {j k : ℕ} (sparse : 2*m≤N) (big : 3≤j) (sm : j≤m-2)
    (pos : 1≤k) (lt : k<j) : Cheap N m (joint N m j m k+rows N (m-j) (m-j)) := by
  let x := k-1
  let y := j-k-1
  let z := m-j-1
  have e := row (N:=N) (show x+1≤m by omega) (by omega)
  have f := row (N:=N) (show y+1≤m-k by omega) (by omega)
  have g := row (N:=N) (show z+1≤z+1 from le_rfl) (by omega)
  have l := merge (N:=N) (x:=x) (y:=y) (by omega)
  have cross : x+y+z-1≤(x+y)*z := by
    have p := Nat.mul_le_mul_left (z-1) (show 1≤x+y by omega)
    rw [Nat.mul_one,Nat.mul_comm] at p
    rw [Nat.mul_sub,Nat.mul_one] at p
    have := Nat.mul_le_mul_left (x+y) (show 1≤z by omega)
    rw [Nat.mul_one] at this
    omega
  have r := gain (N:=N) (x:=x+y) (y:=z) (by omega) le_rfl cross
  have u : m-k=y+z+2 := by omega
  have v : m=x+y+z+3 := by omega
  rw [u] at f
  rw [v] at e
  unfold Cheap joint
  rw [show m-j=z+1 by omega,show j-k=y+1 by omega,u,show k=x+1 by omega,
    show m-3=x+y+z by omega,show m-4=x+y+z-1 by omega,show m-1=x+y+z+2 by omega,v]
  nlinarith only [e,f,g,l,r,Nat.zero_le (277-N)]

private theorem core_save {k : ℕ} (sparse : 2*m≤N) (pos : 1≤k) (sm : k≤m-3) :
    Cheap N m (joint N m (m-1) (m-1) k+rows N 1 1+rows N 1 1) := by
  let x := k-1
  let y := m-k-2
  have e := row (N:=N) (show x+1≤m by omega) (by omega)
  have f := row (N:=N) (show y+1≤y+1 from le_rfl) (by omega)
  have g := row (N:=N) (x:=0) (show 0+1≤1 by decide) (by omega)
  rw [show loss 0=0 by decide] at g
  have xy : x≤x*y := by simpa using Nat.mul_le_mul_left x (show 1≤y by omega)
  have r := gain (N:=N) (x:=x) (y:=y) (a:=x*y+y-1) (by omega) (by omega) (by omega)
  have id := congrArg (fun a => (N+41)*a)
    (Nat.sub_add_cancel (show 1≤x*y+y by omega))
  have v : m=x+y+3 := by omega
  rw [v] at e
  unfold Cheap joint
  rw [show m-1-k=y+1 by omega,show k=x+1 by omega,show m-3=x+y by omega,
    show m-4=x+y-1 by omega,show m-1=x+y+2 by omega,v]
  nlinarith only [e,f,g,r,id,show 277≤N+(277-N) by omega]

def smallLayer (m n : ℕ) := ordinaryCap n m+(n+2*m+n/(m-1))

theorem smallLayer_le (mn : m≤N) (enough : m≤N/(m-2)) : smallLayer m N≤room m N := by
  unfold smallLayer ordinaryCap
  rw [max_eq_right enough]
  exact Nat.add_le_add (min_le_left ..) (by have := Nat.div_le_self N (m-1);omega)

/-- At any sparse cut, failure of the improved mass estimate forces
a small entire layer, including its members with a repeated AP coatom. -/
theorem quota_or_cheap_at {e : ℕ} (rate : Price N m e) (flat : 2*m≤e)
    (low : 5≤m)
    (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (sub : A⊆CrookedMembers F) (size : ∀ V∈A,V.card=m) :
    Cheap e m (mass F) ∨ A.card≤smallLayer m N := by
  have sparse := cut.sparse
  by_cases small : Cheap e m (mass F)
  · exact .inl small
  right
  have paid {z : ℕ} (ok : Cheap e m z) : z<mass F := by unfold Cheap at ok small; omega
  have sep : Close N m F e := by
    intro J K a b h
    by_contra! small
    have z := combine_at rate le_rfl (Nat.sub_le m 1) law cut a.2.2 b.2.2 a.1.le b.1.le (by omega)
    have p := Finset.card_pos.mpr h
    exact (paid (core_save flat p (by omega))).not_ge z
  have rare := clusters_at rate law (by omega) (by omega) sub size sep
  let B := A.filter fun S => ¬Repeated A m S
  have i : B⊆A := Finset.filter_subset _ _
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have price : B.card≤ordinaryCap N m := by
    apply petals law cut (i.trans inc) (fun _ h => size _ (i h)) (by omega)
    intro S hs U hu ne big
    have a := size S (i hs)
    have b := size U (i hu)
    have lt := proper law (sub (i hs)) (sub (i hu)) ne
    have sm : (S∩U).card≤m-2 := by
      by_contra! no
      exact (Finset.mem_filter.mp hs).2 ⟨U,i hu,by omega⟩
    have cov : Cover N F (S∩U) (rows e (m-(S∩U).card) (m-(S∩U).card)) :=
      shared_at rate (Nat.sub_le m _) law (inc (i hs)) (inc (i hu)) (Finset.card_pos.mp (by omega))
        (Finset.card_pos.mp (by omega)) (by omega) (by omega) (by omega)
    apply locked_at rate law cut cov
    intro k pos h
    exact paid (split_save flat big sm pos h)
  have part : (A.filter (Repeated A m)).card+B.card=A.card := Finset.card_filter_add_card_filter_not _
  unfold smallLayer
  omega

theorem quota_or_cheap (_lo : 277≤N) (hi : N≤720) (low : 5≤m) (enough : m≤N/(m-2))
    (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (sub : A⊆CrookedMembers F) (size : ∀ V∈A,V.card=m) :
    Cheap N m (mass F) ∨ A.card≤room m N :=
  (quota_or_cheap_at (Price.usual hi) (by have := cut.sparse; omega) low law cut sub size).imp_right
    (fun h => h.trans (smallLayer_le (by have := cut.sparse; omega) enough))

end JSP233.GradeBlock
