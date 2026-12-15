module

public import Erdos272.Counting.N710.ShortTariff

@[expose] public section
namespace JSP233.PrefixMass
open StarCompletion SourceBridge208
open SpikeWeight (extra)
open ShortCost (peaks uniform)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Charge each member to its first hit in P. The allowance at that
hit drops by h for every earlier point, whatever order was chosen. -/
theorem first {P : Finset ℤ} {A : Finset (Finset ℤ)} {h : ℕ}
    {f : Finset ℤ → ℕ} {fee : ℤ → ℕ}
    (meet : ∀ S∈A,(S∩P).Nonempty)
    (bound : ∀ x∈P, ∀ X⊆P, x∉X → ∀ C⊆A,
      (∀ S∈C,x∈S) → (∀ S∈C,Disjoint S X) →
      (∑ S∈C,f S)+X.card*h≤fee x) :
    (∑ S∈A,f S)+P.card.choose 2*h≤∑ x∈P,fee x := by
  induction P using Finset.induction_on generalizing A with
  | empty =>
    have : A=∅ := Finset.eq_empty_of_forall_notMem (fun S hs => by simpa using meet S hs)
    simp [this]
  | @insert y P fresh ih =>
    let C := A.filter fun S => (S∩P).Nonempty
    let D := A.filter fun S => ¬(S∩P).Nonempty
    have sub : D⊆A := Finset.filter_subset _ _
    have skip (S) (hs : S∈D) : Disjoint S P :=
      Finset.disjoint_left.mpr fun z hz hp => (Finset.mem_filter.mp hs).2 ⟨z,Finset.mem_inter.mpr ⟨hz,hp⟩⟩
    have last (S) (hs : S∈D) : y∈S := by
      obtain ⟨z,hz⟩ := meet S (sub hs)
      obtain ⟨mem,i⟩ := Finset.mem_inter.mp hz
      rcases Finset.mem_insert.mp i with rfl|d
      · exact mem
      exact (Finset.disjoint_left.mp (skip S hs) mem d).elim
    have inc := Finset.subset_insert y P
    have charge := bound y (Finset.mem_insert_self y P) P inc fresh D sub last skip
    have rest := ih (A:=C) (fun _ h => (Finset.mem_filter.mp h).2)
      (fun x hx X hX h B u => bound x (inc hx) X (hX.trans inc) h B (u.trans (Finset.filter_subset _ _)))
    rw [Finset.card_insert_of_notMem fresh,Finset.sum_insert fresh,
      show (P.card+1).choose 2=P.card+P.card.choose 2 from by simpa using Nat.choose_succ_succ P.card 1,
      Nat.add_mul,←Finset.sum_filter_add_sum_filter_not A (fun S => (S∩P).Nonempty)]
    dsimp only [C] at rest
    dsimp only [D] at charge
    omega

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


/-- All members containing x already miss X. Intersecting P with the
remaining ground lets both preceding lists be subtracted without overlap. -/
theorem second {N u : ℕ} {F A : Finset (Finset ℤ)} {x : ℤ} {P X : Finset ℤ}
    (law : Legal (Ground N) F) (inc : A⊆F) (hi : N≤720)
    (sub : P⊆Ground N) (miss : x∉P) (len : P.card≤u)
    (left : ∀ S∈A,x∈S) (meet : ∀ S∈A,(S∩P).Nonempty)
    (inside : X⊆Ground N) (avoid : ∀ S∈A,Disjoint S X) :
    (∑ S∈A,min 5 (Defect S))+X.card*u≤u*(N+41)+318 := by
  let Q := P\X
  have qsub : Q⊆P := Finset.sdiff_subset
  have qhit (S) (hs : S∈A) : (S∩Q).Nonempty := by
    obtain ⟨y,h⟩ := meet S hs
    obtain ⟨a,b⟩ := Finset.mem_inter.mp h
    exact ⟨y,Finset.mem_inter.mpr ⟨a,Finset.mem_sdiff.mpr ⟨b,Finset.disjoint_left.mp (avoid S hs) a⟩⟩⟩
  have lim : X.card≤N := by simpa only [ground_card] using Finset.card_le_card inside
  have total := first (h:=1) (fee:=fun y => N+57-X.card+extra (y-x).natAbs peaks)
      (f:=fun S => min 5 (Defect S)) qhit (by
    intro y hy Y ys _ C ca all skip
    have legal : Legal (Ground N) C := ⟨fun S h => law.1 S (inc (ca h)),
      fun S h T t => law.2 S (inc (ca h)) T (inc (ca t))⟩
    have lx : ∀ S∈C,x∈S := fun S h => left S (ca h)
    have ds : Disjoint Y X := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (ys h)).2
    have sp := Finset.union_subset (ys.trans (qsub.trans sub)) inside
    have rest (S) (hs : S∈C) : Disjoint S (Y∪X) := Finset.disjoint_union_right.mpr
      ⟨skip S hs,avoid S (ca hs)⟩
    have xy : x≠y := fun e => miss (e.symm ▸ qsub hy)
    rcases lt_or_gt_of_ne xy with l|l
    · have bound := ShortTrace.pair_mass (by decide : 720≤949) peaks uniform legal l lx all hi sp rest
      rw [Finset.card_union_of_disjoint ds] at bound
      rw [show (y-x).natAbs=(y-x).toNat by omega]
      omega
    have bound := ShortTrace.pair_mass (by decide : 720≤949) peaks uniform legal l all lx hi sp rest
    rw [Finset.card_union_of_disjoint ds] at bound
    rw [show (y-x).natAbs=(x-y).toNat by omega]
    omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at total
  have bill := (both Q x peaks).trans (show 2*(peaks.map Prod.snd).sum≤182 by decide)
  have save : 16*Q.card ≤ Q.card.choose 2+136 := by
    have pr : 0≤((Q.card:ℤ)-16)*((Q.card:ℤ)-17) := by
      by_cases h : Q.card≤16
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have b : 33*Q.card≤Q.card*Q.card+272 := by
      exact_mod_cast (show 33*(Q.card:ℤ)≤(Q.card:ℤ)*Q.card+272 by linarith only [pr])
    rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one]
    omega
  have q := Nat.mul_le_mul_right (N+41-X.card) ((Finset.card_le_card qsub).trans len)
  have eq : N+57-X.card=N+41-X.card+16 := by omega
  rw [eq,Nat.mul_add,Nat.mul_comm Q.card 16] at total
  have done := congrArg (fun a => u*a) (show N+41-X.card+X.card=N+41 by omega)
  rw [Nat.mul_add,Nat.mul_comm u X.card] at done
  omega

/-- Apply the same rule to the first transversal. The second
transversals can depend on the point being charged. -/
theorem double {N u : ℕ} {F A : Finset (Finset ℤ)} {P : Finset ℤ}
    (law : Legal (Ground N) F) (inc : A⊆F) (hi : N≤720)
    (sub : P⊆Ground N) (meet : ∀ S∈A,(S∩P).Nonempty)
    (secondaries : ∀ x∈P,∃ Q⊆Ground N,x∉Q ∧ Q.card≤u ∧ ∀ S∈A,(S∩Q).Nonempty) :
    (∑ S∈A,min 5 (Defect S))+P.card.choose 2*u ≤ P.card*(u*(N+41)+318) := by
  have h := first (f:=fun S => min 5 (Defect S)) (h:=u) (fee:=fun _ => u*(N+41)+318) meet (by
    intro x hx X xs _ C ca left skip
    obtain ⟨Q,qsub,miss,len,hit⟩ := secondaries x hx
    exact second law (ca.trans inc) hi qsub miss len left (fun S hs => hit S (ca hs))
      (xs.trans sub) skip)
  simpa only [Finset.sum_const,smul_eq_mul] using h

#print axioms double
end JSP233.PrefixMass
