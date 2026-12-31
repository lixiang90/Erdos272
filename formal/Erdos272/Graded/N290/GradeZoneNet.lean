module

public import Erdos272.Graded.N290.GradeZoneCredit
public import Erdos272.Graded.N294.GradeSquareNet
import all Erdos272.Graded.N310.GradeFourthNet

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

open GradeFour (mean cell amount balance)
open GradeCorner (Covered valid radius full)
open GradeTern (three)
open GradeSquare (reach ready offer priceAt bill)

variable {k z Y w h p s u v a b e : ℕ} {T : Finset ℤ}

private theorem collect (hi : n≤317) (law : Legal (Ground n) F)
    (cut : Cut n F m c T) (dens : e≠0 → GradeOmit.Dense n e (StepAP F 1).card)
    (small : Y≤four F) (obs : Y≤z) (k h w : ℕ) :
    let q := offer n k m h w e z
    q.1≤w ∧ q.2≤h*bank F n k+q.1*(z-Y) := by
  unfold offer
  generalize reach n e m=d
  obtain ⟨t,r⟩ := d
  dsimp only
  split
  · rename_i ok
    obtain ⟨⟨nz,pr,cheap,fit,many⟩,paid⟩ := ok
    have enough := (dens nz).1
    have price : h≤r*((h+r-1)/r) := by
      have := Nat.lt_mul_div_succ (h+r-1) pr
      rw [Nat.mul_succ] at this
      omega
    exact ⟨paid,earned hi law cut fit (by omega) cheap pr small obs price k⟩
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

noncomputable def owedPair (F : Finset (Finset ℤ)) (n t h u v p : ℕ) :=
  u*three F+v*four F-((h-p)*bank F n (t-1)+
    ∑ d∈Finset.Icc 1 (n-1),saved (F.filter fun S => ¬S.card<t) n (t-1) h d)

variable {t₀ : ℕ}

theorem due (_lo : 290≤n) (hi : n≤317) (law : Legal (Ground n) F)
    (cut : Cut n F m c T) (len : s+2≤n)
    (dens : e≠0 → GradeOmit.Dense n e (StepAP F 1).card)
    (small : three F≤a) (big : four F≤b) :
    owedPair F n t₀ h u v p≤bill n (t₀-1) m h s u v e p a b := by
  have le : three F≤four F :=
    Finset.sum_le_sum fun S _ => min_le_min_right _ (by decide : 3≤4)
  obtain ⟨cap,down,up⟩ := GradeFour.average (u:=u) (v:=v) le small big
  let w := u+v
  let z := mean u v a b
  let q := offer n (t₀-1) m (h-p) w e z
  let y := mean u v (three F) (four F)
  have vq : q.1≤w ∧ q.2≤(h-p)*bank F n (t₀-1)+q.1*(z-y) :=
    collect hi law cut dens down up _ _ _
  have atR {r g : ℕ} (size : 2*r<n) (cov : r=0 ∨ Covered n r F) (hg : 0<g)
      (cheap : 2*m≤cell n r g) :
      owedPair F n t₀ h u v p≤priceAt n (t₀-1) m h s w z r g q := by
    let j := min s (cell n r g*(w-q.1)/h)
    let G := F.filter fun S => ¬S.card<t₀
    have paid : j*h≤cell n r g*(w-q.1) :=
      (Nat.mul_le_mul_right _ (min_le_right ..)).trans (Nat.div_mul_le_self ..)
    have sub : G⊆F := Finset.filter_subset _ _
    have short : j+2≤n := by unfold j; omega
    have grant := balance hi size law cut cov hg cheap sub down up short paid (t₀-1)
    change u*three F+v*four F≤w*y at cap
    change y≤z at up
    have both := Nat.add_le_add vq.2 grant
    have eq : q.1*(z-y)+(w-q.1)*(z-y)+w*y=w*z := by
      rw [←Nat.add_mul,Nat.add_sub_of_le vq.1,←Nat.mul_add,Nat.sub_add_cancel up]
    unfold owedPair priceAt
    dsimp only [G,j,y,z,w] at both cap eq ⊢
    omega
  have old : owedPair F n t₀ h u v p ≤
      if 2*m≤n+28 then priceAt n (t₀-1) m h s w z 0 1 q else w*z := by
    split
    · rename_i cheap
      exact atR (by omega) (Or.inl rfl) (by decide) (by simpa [cell] using cheap)
    exact (Nat.sub_le ..).trans (cap.trans (Nat.mul_le_mul_left _ up))
  unfold bill
  dsimp only
  split
  swap
  · exact old
  rename_i ok
  obtain ⟨⟨nz,width,high⟩,cheap⟩ := ok
  have lower := (dens nz).1
  exact le_min old (atR (by omega) (Or.inr (full law width (by omega))) (by decide) cheap)

end JSP233.GradeZone
