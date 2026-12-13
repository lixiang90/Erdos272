module

public import Erdos272.Counting.N1200.DescentTriangle
public import Erdos272.Counting.N2600.FrontierSurplus

@[expose] public section
namespace JSP233.DescentCount
open StaircaseGeometry StaircaseCertificate StaircaseSupply StaircaseTailBridge29
open LocalizedMiddle208 MiddleJoint51 CoprimeDensity52 ResourceSymmetry56
open DescentTriangle
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem slice {h e r : ℕ} (eh : e≤h) :
    ((coprimeRectangle h r).filter (fun p => p.2=r)).card+e ≤
      h+MixedSupply e r+(if r=1 then 1 else 0) := by
  let M := (Finset.range (e+1)).filter (fun a => 0<a ∧ Nat.gcd a r=1 ∧ a≠r)
  let A := (coprimeRectangle h r).filter (fun p => p.2=r)
  let D : Finset ℕ := if r=1 then {1} else ∅
  have map : Set.MapsTo (Prod.fst : ℕ×ℕ→ℕ) (↑A : Set (ℕ×ℕ)) (↑((Finset.Ioc e h∪M)∪D) : Set ℕ) := by
    intro p hp
    obtain ⟨hp,eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨a,b,_,_,k⟩ := mem_rectangle.mp hp
    rw [eq] at k
    by_cases large : e<p.1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨large,b⟩))
    by_cases same : p.1=r
    · have one : r=1 := by simpa [Nat.Coprime,same] using k
      exact Finset.mem_union_right _ (by simp [D,same,one])
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),a,k.gcd_eq_one,same⟩))
  have inj : Set.InjOn Prod.fst (↑A : Set (ℕ×ℕ)) := by
    intro p hp q hq eq
    exact Prod.ext eq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have count := (Finset.card_le_card_of_injOn _ map inj).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have dc : D.card=(if r=1 then 1 else 0) := by unfold D; split <;> simp
  rw [Nat.card_Ioc,dc] at count
  change A.card+e≤h+M.card+_
  omega

/-- Restoring a missing entry to a profile can add at most one
coprime pair. Only the column at one needs a diagonal correction. -/
private theorem rectangle {h w : ℕ} (e : ℕ→ℕ) (lim : ∀i,e i≤h) (pos : 1≤w) :
    ((coprimeRectangle h w).card:ℝ)+(∑ i∈Finset.Icc 1 w,(e i:ℝ)) ≤
      (h:ℝ)*w+(∑ i∈Finset.Icc 1 w,(MixedSupply (e i) i:ℝ))+1 := by
  have hm : Set.MapsTo (Prod.snd : ℕ×ℕ→ℕ) (↑(coprimeRectangle h w) : Set (ℕ×ℕ))
      (↑(Finset.Icc 1 w) : Set ℕ) := by
    intro p hp
    obtain ⟨_,_,a,b,_⟩ := mem_rectangle.mp hp
    exact Finset.mem_Icc.mpr ⟨a,b⟩
  have each (r) (_ : r∈Finset.Icc 1 w) :
      ((coprimeRectangle h w).filter fun p => p.2=r).card+e r ≤
        h+MixedSupply (e r) r+(if r=1 then 1 else 0) := by
    apply le_trans _ (slice (lim r))
    apply Nat.add_le_add_right
    apply Finset.card_le_card
    intro p hp
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
    obtain ⟨l,u,f,_,c⟩ := mem_rectangle.mp a
    exact Finset.mem_filter.mpr ⟨mem_rectangle.mpr ⟨l,u,f,b.le,c⟩,b⟩
  have count := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,←Finset.card_eq_sum_card_fiberwise hm,
    Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.sum_ite_eq' _ 1,ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl,pos⟩),
    Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel,Nat.mul_comm w h] at count
  exact_mod_cast count

private theorem triangle {h : ℕ} (pos : 2≤h) :
    (∑ i∈Finset.Icc 1 h,(Nat.totient i:ℝ))=((UpperTriangle 0 h).card:ℝ)+1 := by
  have eq : Finset.Icc 1 h=insert 1 (Finset.Icc 2 h) := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
  rw [actual_triangle_totient,TotientTriangle,eq,Finset.sum_insert (by simp),
    Nat.totient_one,Nat.cast_one,Nat.cast_sum,add_comm]

private theorem lower {h w : ℕ} (p : 2≤h) (hw : h≤w) (u : w≤1263) :
    (28787/100000)*((h:ℝ)^2+w^2)+(16/25)*h*w-((w:ℝ)-h)/2-1 ≤
      ((coprimeRectangle h w).card:ℝ)+(UpperTriangle 0 h).card+(UpperTriangle 0 w).card := by
  have a := SymmetricSieve.diagonal (hw.trans (u.trans (by decide)))
  have b := SymmetricSieve.diagonal (u.trans (by decide))
  have c := complete hw
  rw [ite_eq_left (by omega : 0<h)] at a c
  rw [ite_eq_left (by omega : 0<w)] at b
  linarith only [a,b,c,translated hw u]

/-- Complete the profile to a rectangle before estimating its supply. -/
theorem actual {C : Finset (ℕ×ℕ)} (valid : ∀p∈C,Valid p)
    (hl : 2≤Height C) (hr : 2≤Width C) (l : Height C≤1263) (r : Width C≤1263) :
    let h : ℝ := Height C
    let w : ℝ := Width C
    ((Family C).card:ℝ)+(28787/100000)*(h^2+w^2)-(9/25)*h*w-
      h-w-|w-h|/2-4 ≤ (PrimitivePool (Family C)).card := by
  have d : ((Family C).card:ℝ)≤(Family (ValidDown C)).card := by
    exact_mod_cast validDown_demand_mono valid
  have rect := rectangle (fun i => Profile C i-1) (actual_height_le C) (by omega : 1≤Width C)
  have pool := actual_pool_eq_totient C hl hr
  rw [triangle hl,triangle hr] at pool
  dsimp only
  rcases le_total (Height C) (Width C) with le|le
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))]
    linarith only [d.trans (actual_demand_le C),pool,rect,lower hl le r]
  rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast le))]
  have h := lower hr le l
  rw [DescentTriangle.flip] at h
  linarith only [d.trans (actual_demand_le C),pool,rect,h]

#print axioms actual
end
end JSP233.DescentCount
