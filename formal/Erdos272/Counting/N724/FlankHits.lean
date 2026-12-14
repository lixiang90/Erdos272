module

public import Erdos272.Counting.N724.FlankTariff

@[expose] public section
namespace JSP233.FlankPanel
open StarCompletion SourceBridge208 FirstSparseCut20258 PrivatePairExistence Density41
open DescentPrice (Kind)
open Dual1310Window (Cross)
open scoped Classical BigOperators
set_option autoImplicit false
variable (M : Estimate)

theorem spread {u v : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ}
    (meet : ∀ S∈A,(S∩P).Nonempty) (len : P.card≤u) (f : Finset ℤ → ℕ)
    (point : ∀ x∈P,(∑ S∈A.filter (fun S => x∈S),f S)≤v) : (∑ S∈A,f S)≤u*v := by
  have total := FullSurplus65968.weighted_hits A id P f len point
  apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) total
  intro S hs
  rw [ite_eq_left (show (id S ∩ P).Nonempty from meet S hs)]

theorem roundUp {K t : ℕ} (lo : 2≤K) : t≤(K-1)*((t+(K-2))/(K-1)) := by
  have := Nat.div_add_mod (t+(K-2)) (K-1)
  have := Nat.mod_lt (t+(K-2)) (show 0<K-1 by omega)
  omega

/-- The transversal through a common point is charged separately
from the two disjoint differences. The prepayment per first hit
covers both the exceptional distances and triangular rounding. -/
theorem ordinary {N m K v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T X : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c X) (small : N≤M.ceiling)
    (lo : 2≤K) (km : K≤m) (mem : T∈F) (pos : 2≤T.card) (leftCap : T.card≤v) :
    Caps M N F K (v*(m-1)+1) := by
  classical
  intro A sub k use
  let f := fun S => min k (Defect S)
  let W := N+M.fixedPrice k
  have meet {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈A) :
      (S∩P).Nonempty := by
    by_cases eq : S=P
    · simpa [eq] using ne
    exact isAP_nonempty (legal.2 S (sub hs) P hp eq)
  have nt := Finset.card_pos.mp (show 0<T.card by omega)
  obtain ⟨z,hz⟩ := nt
  obtain ⟨U,hu,uz,size⟩ := cut.crooked z (legal.1 T mem hz)
  have hit := (Finset.mem_filter.mp hu).1
  let J := T∩U
  let j := J.card
  have non : J.Nonempty := isAP_nonempty (legal.2 T mem U hit (by rintro rfl; exact uz hz))
  have jp : 0<j := Finset.card_pos.mpr non
  have tj : J⊆T := Finset.inter_subset_left
  have uj : J⊆U := Finset.inter_subset_right
  have jr : j<v := by
    have lt : j<T.card := Finset.card_lt_card ⟨tj,fun s => uz (uj (s hz))⟩
    omega
  let pred := fun S : Finset ℤ => (S∩J).Nonempty
  let D := A.filter (fun S => ¬pred S)
  have covered : (∑ S∈A.filter pred,f S)≤j*(m*W+M.reserve k) := by
    apply spread (P:=J) (fun _ hs => (Finset.mem_filter.mp hs).2) le_rfl
    intro x hx
    obtain ⟨P,hp,miss,low⟩ := cut.crooked x (legal.1 T mem (tj hx))
    have h := (Finset.mem_filter.mp hp).1
    have ne : P.Nonempty := (isAP_nonempty (legal.2 P h T mem (by rintro rfl; exact miss (tj hx)))).mono
      Finset.inter_subset_left
    exact M.second legal ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans sub))
      small use (legal.1 P h) miss (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => meet h ne (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1) low
  have away {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈D) :
      (S∩(P\J)).Nonempty := by
    obtain ⟨h,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨x,hx⟩ := meet hp ne h
    obtain ⟨s,p⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨s,Finset.mem_sdiff.mpr ⟨p,fun e => out ⟨x,Finset.mem_inter.mpr ⟨s,e⟩⟩⟩⟩⟩
  have rest : (∑ S∈D,f S)≤(v-j)*((m-j)*W+M.reserve k) := by
    apply spread (fun _ hs => away mem ⟨z,hz⟩ hs) (by rw [Finset.card_sdiff_of_subset tj]; exact Nat.sub_le_sub_right leftCap _)
    intro x hx
    have miss : x∉U\J := fun hy => (Finset.mem_sdiff.mp hx).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩)
    exact M.second legal ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans sub))
      small use (Finset.sdiff_subset.trans (legal.1 _ hit)) miss (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => away hit (non.mono uj) (Finset.mem_filter.mp hs).1)
      (by rw [Finset.card_sdiff_of_subset uj]; exact Nat.sub_le_sub_right size _)
  have bound : j*m+(v-j)*(m-j)≤v*(m-1)+1 := by
    have jr' : j≤m := by
      have := Finset.card_le_card uj
      change j≤U.card at this
      omega
    have eq : j+(v-j)=v := by omega
    have diff : j+(v-j)≤j*(v-j)+1 := by
      have t := Nat.mul_le_mul_left (j-1) (show 1≤v-j by omega)
      have e := congrArg (fun x => x*(v-j)) (show j-1+1=j by omega)
      simp only [Nat.add_mul,Nat.one_mul] at e
      omega
    have e := congrArg (fun x => x*m) eq
    have e' := congrArg (fun x => (v-j)*x) (show j+(m-j)=m by omega)
    have e'' := congrArg (fun x => v*x) (show m-1+1=m by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at e e' e''
    rw [Nat.mul_comm (v-j) j] at e'
    omega
  have cap := Nat.mul_le_mul_right W bound
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at cap
  rw [←Finset.sum_filter_add_sum_filter_not A pred f]
  have cutPrice := (roundUp (K:=K) (t:=M.reserve k) lo).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right km 1))
  have taxCap : v*M.reserve k≤(v*(m-1)+1)*((M.reserve k+(K-2))/(K-1)) := by
    rw [Nat.add_mul,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left v cutPrice).trans (Nat.le_add_right ..)
  have splitTax := congrArg (fun i => i*M.reserve k) (show j+(v-j)=v by omega)
  rw [Nat.add_mul] at splitTax
  rw [Nat.mul_add] at covered rest
  rw [bonus,←Nat.add_assoc,Nat.mul_add (v*(m-1)+1)]
  apply (Nat.add_le_add covered rest).trans
  dsimp only [W] at *
  omega

/-- Avoiders meet both transversals after the root has been removed.
Only the members through the root need the original omitter of size m. -/
theorem crossed {N m K v p : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T V : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤M.ceiling)
    (lo : 2≤K) (kv : K≤v) (vm : v≤m) (cross : Cross N F c v)
    (mem : V∈F) (ne : V.Nonempty) (size : (V.erase c).card≤p) : Caps M N F K (m+p*(v-1)) := by
  classical
  intro A sub k use
  let f := fun S => min k (Defect S)
  let W := N+M.fixedPrice k
  have meet {P : Finset ℤ} (hp : P∈F) (ne : P.Nonempty) {S} (hs : S∈A) :
      (S∩P).Nonempty := by
    by_cases eq : S=P
    · simpa [eq] using ne
    exact isAP_nonempty (legal.2 S (sub hs) P hp eq)
  have ht := (actual_sparse_membership.mp cut.omitter).1
  let W' := N+bonus M k K
  have reserved : M.reserve k≤(v-1)*((M.reserve k+(K-2))/(K-1)) :=
    (roundUp lo).trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right kv 1))
  have prices {u : ℕ} (h : v-1≤u) : u*W+M.reserve k≤u*W' := by
    dsimp only [W,W',bonus]
    rw [←Nat.add_assoc,Nat.mul_add u (N+M.fixedPrice k)]
    exact Nat.add_le_add_left (reserved.trans (Nat.mul_le_mul_right _ h)) _
  let D := A.filter fun S => c∉S
  have through : (∑ S∈A.filter (fun S => c∈S),f S)≤m*W' := by
    apply le_trans _ (prices (by omega : v-1≤m))
    exact M.second legal ((Finset.filter_subset _ _).trans sub)
      hi use (legal.1 T ht) cut.misses (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => meet ht (Finset.card_pos.mp (by rw [cut.size];omega))
        (Finset.mem_filter.mp hs).1) cut.size.le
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
    exact M.second legal ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans sub))
      hi use ((Finset.erase_subset c P).trans (legal.1 _ hP))
      (fun hy => miss (Finset.mem_erase.mp hy).2)
      (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => away hP ⟨c,root⟩ (Finset.mem_filter.mp hs).1)
      (by rw [Finset.card_erase_of_mem root]; omega)
  change (∑ S∈A,f S)≤(m+p*(v-1))*W'
  rw [←Finset.sum_filter_add_sum_filter_not A (fun S => c∈S) f,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add through rest

theorem flexible {N m v K : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (hi : N≤M.ceiling)
    (lo : 2≤K) (kv : K≤v) (vm : v≤m) (cross : v<m → Cross N F c v) :
    Caps M N F K (m+(v-1)*(v-1)) ∧
      ∀ {s} {V : Finset ℤ}, V∈F → 2≤V.card → V.card≤s → Caps M N F K (m+s*(v-1)) := by
  have mem := (actual_sparse_membership.mp cut.omitter).1
  have sz := cut.size
  rcases vm.eq_or_lt with eq|lt
  · subst v
    constructor
    · rw [show m+(m-1)*(m-1)=m*(m-1)+1 by
        have h := congrArg (fun u => u*(m-1)) (show m-1+1=m by omega)
        simp only [Nat.add_mul,Nat.one_mul] at h
        omega]
      exact ordinary M legal cut hi lo kv mem (by omega) sz.le
    · intro s V hV two small A sub k use
      apply (ordinary M legal cut hi lo kv hV two small A sub k use).trans
      apply Nat.mul_le_mul_right
      omega
  have nt := Finset.card_pos.mp (show 0<T.card by omega)
  obtain ⟨y,hy⟩ := nt
  obtain ⟨P,hP,root,_,short⟩ := cross lt y (legal.1 T mem hy) (by rintro rfl; exact cut.misses hy)
  constructor
  · exact crossed M legal cut hi lo kv vm (cross lt) hP ⟨c,root⟩
      (by rw [Finset.card_erase_of_mem root];omega)
  · intro s V hV two small
    exact crossed M legal cut hi lo kv vm (cross lt) hV (Finset.card_pos.mp (by omega))
      ((Finset.card_le_card (Finset.erase_subset _ _)).trans small)

#print axioms flexible
end JSP233.FlankPanel
