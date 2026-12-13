module

public import Erdos272.Certificates.N1360.Width1360Bands

@[expose] public section
namespace JSP233.Dual1310Window
open SpikeWeight (base peaks extra)
open StarCompletion SourceBridge208 FirstSparseCut20258
open scoped Classical BigOperators
set_option autoImplicit false

open SpikeMass (bonus tax)
open PrivatePairExistence Density41

def Cross (N : ℕ) (F : Finset (Finset ℤ)) (c : ℤ) (v : ℕ) : Prop :=
  ∀ x∈Ground N, x≠c → ∃ S∈F, c∈S ∧ x∉S ∧ S.card≤v

def Caps (N : ℕ) (F : Finset (Finset ℤ)) (K B : ℕ) : Prop :=
  ∀ A⊆F, ∀ k : ℕ, (∑ S∈A,min k (Defect S))≤B*(N+bonus k K)

/-- At the first size with a transversal through c missing each other point,
the strictly shorter crooked members share a pair and have capacity N. -/
theorem threshold {N m K : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (km : K<m) :
    ∃ v, K≤v ∧ v≤m ∧ (v<m → Cross N F c v) ∧
      (K<v → ((CrookedMembers F).filter (fun S => S.card<v)).card≤N) := by
  classical
  let P := fun v => K≤v ∧ (m≤v ∨ Cross N F c v)
  have ex : ∃ v, P v := ⟨m,km.le,.inl le_rfl⟩
  let v := Nat.find ex
  have vm : v≤m := Nat.find_min' ex ⟨km.le,.inl le_rfl⟩
  have spec : P v := Nat.find_spec ex
  refine ⟨v,spec.1,vm,fun lt => spec.2.resolve_left (not_le.mpr lt),?_⟩
  intro lt
  have fails : ¬Cross N F c (v-1) :=
    fun yes => Nat.find_min ex (show v-1<v by omega) ⟨by omega,.inr yes⟩
  unfold Cross at fails
  push Not at fails
  obtain ⟨x,_,ne,common⟩ := fails
  let D := (CrookedMembers F).filter (fun S => S.card<v)
  have sub : D⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have bad : ∀ S∈D, ¬IsAP S := fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have rooted (S) (hs : S∈D) : c∈S := by
    have size := (Finset.mem_filter.mp hs).2
    have small := cut.sparse
    by_contra miss
    have := cut.minimum S (actual_sparse_membership.mpr ⟨sub hs,bad S hs,by omega⟩) miss
    omega
  by_cases non : D.Nonempty
  · have cap := AnchorCompletion38.actual_two_point_crooked_ground_capacity (Ground N) D c x ne.symm non
      ⟨fun S hs => legal.1 S (sub hs),fun S hs U hu => legal.2 S (sub hs) U (sub hu)⟩ bad rooted (by
        intro S hs
        by_contra miss
        have := common S (sub hs) (rooted S hs) miss
        have := (Finset.mem_filter.mp hs).2
        omega)
    rw [ground_card] at cap
    change D.card≤N
    omega
  · rw [show (CrookedMembers F).filter (fun S => S.card<v)=∅ from Finset.not_nonempty_iff_eq_empty.mp non]
    simp

private theorem roundUp {K t : ℕ} (lo : 2≤K) : t≤(K-1)*((t+(K-2))/(K-1)) := by
  have := Nat.div_add_mod (t+(K-2)) (K-1)
  have := Nat.mod_lt (t+(K-2)) (show 0<K-1 by omega)
  omega

theorem ordinary {N m K v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤1700)
    (lo : 2≤K) (km : K≤m) (mem : V∈F) (two : 2≤V.card) (size : V.card≤v) :
    Caps N F K (v*(m-1)+1) := by
  intro A sub k
  have h := SpikeMass.mass (A:=A) (k:=k) (a:=N) legal cut sub mem two size le_rfl hi (lo.trans km)
    (fun S hs => (maxAPSize_le_card S).trans (by simpa only [ground_card] using Finset.card_le_card (legal.1 S (sub hs))))
  apply h.trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  unfold bonus
  apply Nat.add_le_add_left
  let t := tax (peaks k)
  have z := (roundUp (K:=K) (t:=t) lo).trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right km 1))
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0<m-1),Nat.mul_comm,Nat.mul_succ]
  dsimp only [t] at z
  omega

private theorem spread {u v : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ}
    (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤u) (f : Finset ℤ → ℕ)
    (point : ∀ x∈P,(∑ S∈A.filter (fun S => x∈S),f S)≤v) : (∑ S∈A,f S)≤u*v := by
  have total := FullSurplus65968.weighted_hits A id P f len point
  apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) total
  intro S hs
  rw [ite_eq_left (show (id S ∩ P).Nonempty from meet S hs)]

/-- A fixed anchor sees at most two other sites at each distance. -/
private theorem total_extra (P : Finset ℤ) (x : ℤ) (ps : List (ℕ × ℕ)) :
    (∑ y∈P,extra (y-x).natAbs ps)≤tax ps := by
  induction ps with
  | nil => simp [extra,tax]
  | cons t ps ih =>
    let D := P.filter fun y => (y-x).natAbs=t.1
    have sub : D⊆{x+(t.1:ℤ),x-(t.1:ℤ)} := by
      intro y hy
      have := (Finset.mem_filter.mp hy).2
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have two : D.card≤2 := (Finset.card_le_card sub).trans (by
      apply (Finset.card_insert_le ..).trans
      rw [Finset.card_singleton])
    have step := Nat.mul_le_mul_right t.2 two
    simp only [extra,tax,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.sum_const,smul_eq_mul,Nat.mul_add] at ih ⊢
    exact Nat.add_le_add step ih

private theorem second {x : ℤ} {u W k : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ}
    (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤u) (f : Finset ℤ → ℕ)
    (point : ∀ y∈P,(∑ S∈A.filter (fun S => y∈S),f S)≤W+extra (y-x).natAbs (peaks k)) :
    (∑ S∈A,f S)≤u*W+tax (peaks k) := by
  have pay (S) (hs : S∈A) : f S≤∑ y∈P, if y∈S then f S else 0 := by
    obtain ⟨y,hy⟩ := meet S hs
    obtain ⟨ys,yp⟩ := Finset.mem_inter.mp hy
    simpa only [ite_eq_left ys] using Finset.single_le_sum
      (f:=fun y => if y∈S then f S else 0) (fun _ _ => Nat.zero_le _) yp
  apply (Finset.sum_le_sum pay).trans
  rw [Finset.sum_comm]
  simp only [←Finset.sum_filter]
  apply (Finset.sum_le_sum point).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ len) (total_extra P x _)

/-- Avoiders meet both transversals after the root has been removed.
Only the members through the root need the original omitter of size m. -/
theorem crossed {N m K v p : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤1700)
    (lo : 2≤K) (kv : K≤v) (vm : v≤m) (cross : Cross N F c v)
    (mem : V∈F) (ne : V.Nonempty) (size : (V.erase c).card≤p) : Caps N F K (m+p*(v-1)) := by
  classical
  intro A sub k
  let f := fun S => min k (Defect S)
  let W := N+base k
  have paired {C : Finset (Finset ℤ)} {x y : ℤ} (inc : C⊆A)
      (left : ∀ S∈C,x∈S) (right : ∀ S∈C,y∈S) (ne : x≠y) : (∑ S∈C,f S)≤W+extra (y-x).natAbs (peaks k) := by
    have law : Legal (Ground N) C := ⟨fun S hs => legal.1 S (sub (inc hs)),
      fun S hs U hu => legal.2 S (sub (inc hs)) U (sub (inc hu))⟩
    rcases lt_or_gt_of_ne ne with h|h
    · rw [show (y-x).natAbs=(y-x).toNat by omega]
      exact SpikePair.pair_mass law h left right hi
    · rw [show (y-x).natAbs=(x-y).toNat by omega]
      exact SpikePair.pair_mass law h right left hi
  have meet {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈A) :
      (S∩P).Nonempty := by
    by_cases eq : S=P
    · simpa [eq] using ne
    exact isAP_nonempty (legal.2 S (sub hs) P hp eq)
  have ht := (actual_sparse_membership.mp cut.omitter).1
  let W' := N+bonus k K
  have reserved : tax (peaks k)≤(v-1)*((tax (peaks k)+(K-2))/(K-1)) :=
    (roundUp lo).trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right kv 1))
  have prices {u : ℕ} (h : v-1≤u) : u*W+tax (peaks k)≤u*W' := by
    dsimp only [W,W',bonus]
    rw [←Nat.add_assoc,Nat.mul_add u (N+base k)]
    exact Nat.add_le_add_left (reserved.trans (Nat.mul_le_mul_right _ h)) _
  let D := A.filter fun S => c∉S
  have through : (∑ S∈A.filter (fun S => c∈S),f S)≤m*W' := by
    apply le_trans _ (prices (by omega : v-1≤m))
    apply second (x:=c) (fun _ hs => meet ht (Finset.card_pos.mp (by rw [cut.size];omega))
      (Finset.mem_filter.mp hs).1) cut.size.le
    intro y hy
    exact paired (x:=c) (y:=y)
      (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
      (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
      (fun _ hs => (Finset.mem_filter.mp hs).2) (by rintro rfl; exact cut.misses hy)
  have away {P : Finset ℤ} (hp : P∈F) (non : P.Nonempty) {S} (hs : S∈D) :
      (S∩P.erase c).Nonempty := by
    obtain ⟨h,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨y,hy⟩ := meet hp non h
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨a,Finset.mem_erase.mpr ⟨by rintro rfl; exact out a,b⟩⟩⟩
  have rest : (∑ S∈D,f S)≤p*((v-1)*W') := by
    apply spread (fun _ hs => away mem ne hs) size
    intro x hx
    obtain ⟨nx,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨P,hP,root,miss,short⟩ := cross x (legal.1 V mem hx) nx
    apply le_trans _ (prices (u:=v-1) le_rfl)
    apply second (x:=x) (fun _ hs => away hP ⟨c,root⟩ (Finset.mem_filter.mp hs).1)
      (by rw [Finset.card_erase_of_mem root];omega)
    intro y hy
    exact paired (x:=x) (y:=y)
      (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1)
      (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
      (fun _ hs => (Finset.mem_filter.mp hs).2) (by rintro rfl; exact miss (Finset.mem_erase.mp hy).2)
  change (∑ S∈A,f S)≤(m+p*(v-1))*W'
  rw [←Finset.sum_filter_add_sum_filter_not A (fun S => c∈S) f,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add through rest

#print axioms threshold
#print axioms crossed
end JSP233.Dual1310Window
