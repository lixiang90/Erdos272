module

public import Erdos272.Counting.N1200.DescentPair
public import Erdos272.Counting.N1310.Dual1310Cross

@[expose] public section
namespace JSP233.CrowdedMass
open StarCompletion SourceBridge208 FirstSparseCut20258
open SpikeWeight (extra)
open DescentPrice (Kind base peaks)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

def copies (edge : Bool) (d : ℕ) :=
  if edge then if 1094≤d then 0 else if 360≤d then 1 else 2
  else if 734≤d then 0 else if 1094≤2*d then 1 else 2

def tax (edge : Bool) (ps : List (ℕ × ℕ)) :=
  (ps.map fun t => copies edge t.1*t.2).sum

def reserve (k : ℕ) := max (tax true (peaks k)) (tax false (peaks k))+120
def fixedPrice (k : ℕ) := base k-15
def bonus (k r : ℕ) := fixedPrice k+(reserve k+(r-2))/(r-1)

def Caps (N : ℕ) (F : Finset (Finset ℤ)) (K B : ℕ) : Prop :=
  ∀ A⊆F, ∀ k : ℕ, Kind k → (∑ S∈A,min k (Defect S))≤B*(N+bonus k K)

/-- In the outer 360 positions every large displacement has at most
one sign. In the interior none can reach 734. Take the maximum only
after adding the contributions for a fixed base point. -/
private theorem total_extra {N : ℕ} {P : Finset ℤ} (small : N≤1094)
    (sub : P⊆Ground N) {x : ℤ} (hx : x∈Ground N) (ps : List (ℕ × ℕ)) :
    (∑ y∈P,extra (y-x).natAbs ps)≤tax (decide (x≤360 ∨ (N:ℤ)<x+360)) ps := by
  have px := (mem_ground N _).mp hx
  induction ps with
  | nil => simp [extra,tax]
  | cons t ps ih =>
    let D := P.filter fun y => (y-x).natAbs=t.1
    have bound : D.card≤copies (decide (x≤360 ∨ (N:ℤ)<x+360)) t.1 := by
      have zero (far : 1094≤t.1 ∨ (360<x ∧ x+360≤N ∧ 734≤t.1)) : D.card≤0 := by
        apply le_of_eq
        rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨inP,eq⟩ := Finset.mem_filter.mp hy
        have := (mem_ground N _).mp (sub inP)
        omega
      have one (wide : 1094≤2*t.1 ∨ ((x≤360 ∨ (N:ℤ)<x+360) ∧ 360≤t.1)) : D.card≤1 := by
        apply Finset.card_le_one.mpr
        intro u hu v hv
        obtain ⟨uP,du⟩ := Finset.mem_filter.mp hu
        obtain ⟨vP,dv⟩ := Finset.mem_filter.mp hv
        have h := (mem_ground N _).mp (sub uP)
        have h' := (mem_ground N _).mp (sub vP)
        omega
      have two : D.card≤2 := by
        have inc : D⊆{x+(t.1:ℤ),x-(t.1:ℤ)} := by
          intro y hy
          have := (Finset.mem_filter.mp hy).2
          simp only [Finset.mem_insert,Finset.mem_singleton]
          omega
        apply (Finset.card_le_card inc).trans
        apply (Finset.card_insert_le ..).trans
        rw [Finset.card_singleton]
      simp only [copies,decide_eq_true_eq]
      split_ifs <;> first | exact two | exact zero (by omega) | exact one (by omega)
    have step := Nat.mul_le_mul_right t.2 bound
    simp only [extra,tax,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.sum_const,smul_eq_mul] at ih ⊢
    exact Nat.add_le_add step ih

/-- Each set is assigned to its first hit. At the last point, all
previous points of the transversal are unavailable in the pair estimate. -/
private theorem partition {N k : ℕ} {A : Finset (Finset ℤ)} {x : ℤ} {P : Finset ℤ}
    (law : Legal (Ground N) A) (small : N≤1263) (use : Kind k) (sub : P⊆Ground N)
    (miss : x∉P) (left : ∀ S∈A,x∈S) (meet : ∀ S∈A,(S∩P).Nonempty) :
    (∑ S∈A,min k (Defect S))+P.card.choose 2 ≤
    P.card*(N+base k)+(∑ y∈P,extra (y-x).natAbs (peaks k)) := by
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
    have charge : (∑ S∈D,min k (Defect S))+P.card≤N+base k+extra (y-x).natAbs (peaks k) := by
      rcases lt_or_gt_of_ne yp with l|l
      · rw [show (y-x).natAbs=(y-x).toNat by omega]
        exact DescentPair.pair_mass (valid inside) l lx right small use sp skip
      rw [show (y-x).natAbs=(x-y).toNat by omega]
      exact DescentPair.pair_mass (valid inside) l right lx small use sp skip
    rw [Finset.card_insert_of_notMem fresh,Finset.sum_insert fresh,Nat.succ_mul,
      show (P.card+1).choose 2=P.card+P.card.choose 2 from by
        simpa using Nat.choose_succ_succ P.card 1,
      ←Finset.sum_filter_add_sum_filter_not A (fun S => (S∩P).Nonempty)]
    dsimp only [C] at rest
    dsimp only [D] at charge
    omega

theorem second {N u k : ℕ} {F A : Finset (Finset ℤ)} {x : ℤ} {P : Finset ℤ}
    (legal : Legal (Ground N) F) (inc : A⊆F) (small : N≤1094) (use : Kind k)
    (sub : P⊆Ground N) (miss : x∉P) (left : ∀ S∈A,x∈S)
    (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤u) :
    (∑ S∈A,min k (Defect S))≤u*(N+fixedPrice k)+reserve k := by
  have law : Legal (Ground N) A :=
    ⟨fun S hs => legal.1 S (inc hs),fun S hs T ht => legal.2 S (inc hs) T (inc ht)⟩
  by_cases ne : A.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨S,hs⟩ := ne
  have cost := partition law (by omega) use sub miss left meet
  have pay := total_extra small sub (law.1 S hs (left S hs)) (peaks k)
  have maxTax : (∑ y∈P,extra (y-x).natAbs (peaks k))≤max (tax true (peaks k)) (tax false (peaks k)) := by
    apply pay.trans
    cases decide (x≤360 ∨ (N:ℤ)<x+360)
    · exact le_max_right ..
    · exact le_max_left ..
  have saving : 15*P.card ≤ P.card.choose 2+120 := by
    have prod := Nat.mul_sub P.card P.card 1
    have both : 0≤((P.card:ℤ)-15)*((P.card:ℤ)-16) := by
      by_cases h : P.card≤15
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have sharp : 31*P.card≤P.card*P.card+240 := by
      exact_mod_cast (show 31*(P.card:ℤ)≤(P.card:ℤ)*P.card+240 by linarith only [both])
    rw [Nat.choose_two_right]
    rw [Nat.mul_one] at prod
    omega
  have eq : N+base k=N+fixedPrice k+15 := by unfold fixedPrice base; split_ifs <;> omega
  rw [eq,Nat.mul_add] at cost
  have lim := Nat.mul_le_mul_right (N+fixedPrice k) len
  unfold reserve
  omega

#print axioms second
end JSP233.CrowdedMass
