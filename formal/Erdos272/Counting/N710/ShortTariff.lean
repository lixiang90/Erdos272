module

public import Erdos272.Counting.N710.ShortPair
public import Erdos272.Counting.N710.ShortPeaks
public import Erdos272.Counting.N724.FlankTariff
public import Erdos272.Certificates.N900.ReachBands

@[expose] public section
namespace JSP233.ShortPanel
open StarCompletion SourceBridge208 FirstSparseCut20258
open SpikeWeight (extra)
open DescentPrice (Kind)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

open FlankPanel (Estimate)
open ShortCost (bill)

variable {n : ℕ} {peaks : List (ℕ×ℕ)}

private theorem both (P : Finset ℤ) (x : ℤ) (ps : List (ℕ × ℕ)) :
    (∑ y∈P,extra (y-x).natAbs ps)≤2*(ps.map Prod.snd).sum := by
  induction ps with
  | nil => simp [extra]
  | cons t ps ih =>
    let D := P.filter fun y => (y-x).natAbs=t.1
    have bound : D.card≤2 := by
      have inc : D⊆{x+(t.1:ℤ),x-(t.1:ℤ)} := by
        intro y hy
        have := (Finset.mem_filter.mp hy).2
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      apply (Finset.card_le_card inc).trans
      apply (Finset.card_insert_le ..).trans
      rw [Finset.card_singleton]
    simp only [extra,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.sum_const,smul_eq_mul,Nat.mul_add] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_right _ bound) ih

/-- Each set is assigned to its first hit. At the last point, all
previous points of the transversal are unavailable in the pair estimate. -/
private theorem partition (cap : n≤735)
    (bound : ∀ {g : ℕ}, 0<g → g≤n-1 → bill n g≤59+extra g peaks) {N : ℕ} {A : Finset (Finset ℤ)} {x : ℤ} {P : Finset ℤ}
    (law : Legal (Ground N) A) (small : N≤n) (sub : P⊆Ground N)
    (miss : x∉P) (left : ∀ S∈A,x∈S) (meet : ∀ S∈A,(S∩P).Nonempty) :
    (∑ S∈A,min 5 (Defect S))+P.card.choose 2 ≤
    P.card*(N+57)+(∑ y∈P,extra (y-x).natAbs peaks) := by
  classical
  induction P using Finset.induction_on generalizing A with
  | empty =>
    have h : A=∅ := Finset.eq_empty_of_forall_notMem (fun S hs => by simpa using meet S hs)
    simp [h]
  | @insert y P fresh ih =>
    have sp := (Finset.subset_insert y P).trans sub
    have yp : x≠y := fun h => miss (h.symm ▸ Finset.mem_insert_self y P)
    let C := A.filter fun S => (S∩P).Nonempty
    let D := A.filter fun S => ¬(S∩P).Nonempty
    have inside : D⊆A := Finset.filter_subset _ _
    have valid {H} (h : H⊆A) : Legal (Ground N) H :=
      ⟨fun S hs => law.1 S (h hs),fun S hs T ht => law.2 S (h hs) T (h ht)⟩
    have rest := ih (A:=C) (valid (Finset.filter_subset _ _)) sp (fun hx => miss (Finset.mem_insert_of_mem hx))
      (fun S hs => left S (Finset.mem_filter.mp hs).1) (fun _ hs => (Finset.mem_filter.mp hs).2)
    have skip (S) (hs : S∈D) : Disjoint S P :=
      Finset.disjoint_left.mpr fun z hz hzP => (Finset.mem_filter.mp hs).2 ⟨z,Finset.mem_inter.mpr ⟨hz,hzP⟩⟩
    have right (S) (hs : S∈D) : y∈S := by
      obtain ⟨z,hz⟩ := meet S (inside hs)
      obtain ⟨zs,zp⟩ := Finset.mem_inter.mp hz
      rcases Finset.mem_insert.mp zp with rfl|a
      · exact zs
      exact False.elim (Finset.disjoint_left.mp (skip S hs) zs a)
    have lx (S) (hs : S∈D) : x∈S := left S (inside hs)
    have charge : (∑ S∈D,min 5 (Defect S))+P.card≤N+57+extra (y-x).natAbs peaks := by
      rcases lt_or_gt_of_ne yp with l|l
      · rw [show (y-x).natAbs=(y-x).toNat by omega]
        exact ShortTrace.pair_mass (by omega : n≤949) peaks bound (valid inside) l lx right small sp skip
      rw [show (y-x).natAbs=(x-y).toNat by omega]
      exact ShortTrace.pair_mass (by omega : n≤949) peaks bound (valid inside) l right lx small sp skip
    rw [Finset.card_insert_of_notMem fresh,Finset.sum_insert fresh,Nat.succ_mul,
      show (P.card+1).choose 2=P.card+P.card.choose 2 from by
        simpa using Nat.choose_succ_succ P.card 1,
      ←Finset.sum_filter_add_sum_filter_not A (fun S => (S∩P).Nonempty)]
    dsimp only [C] at rest
    dsimp only [D] at charge
    omega

def estimate (cap : n≤735) (peaks : List (ℕ×ℕ))
    (bound : ∀ {g : ℕ}, 0<g → g≤n-1 → bill n g≤59+extra g peaks) : Estimate where
  ceiling := n
  fixedPrice k := if k=5 then 41 else CrowdedMass.fixedPrice k
  reserve k := if k=5 then 2*(peaks.map Prod.snd).sum+136 else CrowdedMass.reserve k
  second := by
    intro N u k F A x P legal inc small use sub miss left meet len
    by_cases five : k=5
    swap
    · simp only [ite_eq_right five]
      exact CrowdedMass.second legal inc (by omega) use sub miss left meet len
    subst k
    simp only [ite_true]
    have law : Legal (Ground N) A :=
      ⟨fun S hs => legal.1 S (inc hs),fun S hs T ht => legal.2 S (inc hs) T (inc ht)⟩
    have cost := partition cap bound law small sub miss left meet
    have tax : (∑ y∈P,extra (y-x).natAbs peaks)≤2*(peaks.map Prod.snd).sum := both P x peaks
    have saving : 16*P.card ≤ P.card.choose 2+136 := by
      have prod := Nat.mul_sub P.card P.card 1
      have both : 0≤((P.card:ℤ)-16)*((P.card:ℤ)-17) := by
        by_cases h : P.card≤16
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      have sharp : 33*P.card≤P.card*P.card+272 := by
        exact_mod_cast (show 33*(P.card:ℤ)≤(P.card:ℤ)*P.card+272 by linarith only [both])
      rw [Nat.choose_two_right]
      rw [Nat.mul_one] at prod
      omega
    rw [show N+57=N+41+16 by omega,Nat.mul_add] at cost
    have lim := Nat.mul_le_mul_right (N+41) len
    omega

def latest := estimate (by decide : 720≤735) ShortCost.peaks ShortCost.uniform

theorem reserve_five : latest.reserve 5=318 := by decide

theorem sharp_five {N u : ℕ} {F A : Finset (Finset ℤ)} {x : ℤ} {P : Finset ℤ}
    (legal : Legal (Ground N) F) (inc : A⊆F) (hi : N≤720) (sub : P⊆Ground N) (miss : x∉P)
    (left : ∀ S∈A,x∈S) (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤u) :
    (∑ S∈A,min 5 (Defect S))≤u*(N+41)+318 :=
  latest.second legal inc hi (by decide : Kind 5) sub miss left meet len

theorem second_five {N u : ℕ} {F A : Finset (Finset ℤ)} {x : ℤ} {P : Finset ℤ}
    (legal : Legal (Ground N) F) (inc : A⊆F) (hi : N≤720) (sub : P⊆Ground N) (miss : x∉P)
    (left : ∀ S∈A,x∈S) (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤u) :
    (∑ S∈A,min 5 (Defect S))≤u*(N+41)+330 :=
  (sharp_five legal inc hi sub miss left meet len).trans (by omega)

#print axioms second_five
#print axioms sharp_five
end JSP233.ShortPanel
