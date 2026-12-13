module

public import Erdos272.Counting.N1050.CrowdedCover

@[expose] public section
namespace JSP233.CrowdedWindow
open StarCompletion SourceBridge208 FirstSparseCut20258 Density41 PrivatePairExistence
open CrowdedMass (Caps fixedPrice reserve bonus second)
open Dual1310Window (Cross)
open scoped Classical BigOperators
set_option autoImplicit false

def middle (m v : ℕ) :=
  if v=m then (m-2)*m+4 else m+((v-1-1)*(v-1)+1)

private theorem hit {N : ℕ} {F : Finset (Finset ℤ)} {P : Finset ℤ}
    (legal : Legal (Ground N) F) (hp : P∈F) (ne : P.Nonempty)
    (S) (hs : S∈F) : (S∩P).Nonempty := by
  by_cases eq : S=P
  · simpa [eq] using ne
  exact isAP_nonempty (legal.2 S hs P hp eq)

/-- Two members meeting in at least two points but differing by at
least two points give a quadratic saving in the transversal count. -/
theorem unrooted {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P Q : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (small : N≤1094)
    (base : 5≤m) (hp : P∈F) (hq : Q∈F) (lp : P.card≤m) (lq : Q.card≤m)
    (lo : 2≤(P∩Q).card) (hi : (P∩Q).card≤m-2) :
    Caps N F (m-1) (middle m m) := by
  intro A sub k use
  have non := Finset.card_pos.mp (show 0<(P∩Q).card by omega)
  rw [middle,ite_eq_left rfl]
  apply two_hits (u:=m) legal sub small k use (by omega) lp lq (legal.1 _ hq)
    (fun S hs => hit legal hp (non.mono Finset.inter_subset_left) S (sub hs))
    (fun S hs => hit legal hq (non.mono Finset.inter_subset_right) S (sub hs))
  · intro x hx
    obtain ⟨U,hu,miss,size⟩ := cut.crooked x (legal.1 P hp hx)
    have hf := (Finset.mem_filter.mp hu).1
    have ne : U.Nonempty := (isAP_nonempty (legal.2 U hf P hp
      (by rintro rfl; exact miss hx))).mono Finset.inter_subset_left
    exact ⟨U,legal.1 U hf,miss,size,fun S hs => hit legal hf ne S (sub hs)⟩
  · exact shape lo (by omega)
  · rw [show m-1-1=m-2 by omega,Nat.mul_comm]
    omega

private theorem roundUp {K t : ℕ} (lo : 2≤K) : t≤(K-1)*((t+(K-2))/(K-1)) := by
  have := Nat.div_add_mod (t+(K-2)) (K-1)
  have := Nat.mod_lt (t+(K-2)) (show 0<K-1 by omega)
  omega

/-- Off the root, both transversals lose one point. Their common
part is nonempty, so the endpoint coefficient is (v−2)(v−1)+1. -/
theorem rooted {N m v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P Q : Finset ℤ}
    (legal : Legal (Ground N) F) (cut : Cut N F m c T) (small : N≤1094)
    (base : 5≤v) (vm : v<m) (cross : Cross N F c v)
    (hp : P∈F) (hq : Q∈F) (lp : P.card≤v) (lq : Q.card≤v) (pc : c∈P) (qc : c∈Q)
    (lo : 2≤(P∩Q).card) (hi : (P∩Q).card<v) :
    Caps N F (v-1) (middle m v) := by
  classical
  intro A sub k use
  let D := A.filter fun S => c∉S
  have root : (∑ S∈A.filter (fun S => c∈S), min k (Defect S))≤m*(N+bonus k (v-1)) := by
    have ht := (actual_sparse_membership.mp cut.omitter).1
    have nt := Finset.card_pos.mp (show 0<T.card by rw [cut.size]; omega)
    have r := second legal ((Finset.filter_subset (fun S => c∈S) A).trans sub)
      small use (legal.1 T ht) cut.misses (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun S hs => hit legal ht nt S (sub (Finset.mem_filter.mp hs).1)) cut.size.le
    apply r.trans
    rw [bonus,←Nat.add_assoc,Nat.mul_add m (N+fixedPrice k)]
    exact Nat.add_le_add_left ((roundUp (by omega : 2≤v-1)).trans
      (Nat.mul_le_mul_right _ (by omega : v-1-1≤m))) _
  have meet {U} (hu : U∈F) (cu : c∈U) (S) (hs : S∈D) : (S∩U.erase c).Nonempty := by
    obtain ⟨inA,miss⟩ := Finset.mem_filter.mp hs
    obtain ⟨x,hx⟩ := hit legal hu ⟨c,cu⟩ S (sub inA)
    obtain ⟨xs,xu⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨xs,Finset.mem_erase.mpr ⟨by rintro rfl; exact miss xs,xu⟩⟩⟩
  have rem : (∑ S∈D,min k (Defect S))≤((v-1-1)*(v-1)+1)*(N+bonus k (v-1)) := by
    apply two_hits (P:=P.erase c) (Q:=Q.erase c) (u:=v-1) legal
      ((Finset.filter_subset _ _).trans sub) small k use (by omega)
      (by rw [Finset.card_erase_of_mem pc];omega) (by rw [Finset.card_erase_of_mem qc];omega)
      ((Finset.erase_subset _ _).trans (legal.1 _ hq)) (meet hp pc) (meet hq qc)
    · intro x hx
      obtain ⟨ne,xp⟩ := Finset.mem_erase.mp hx
      obtain ⟨U,hu,cu,miss,size⟩ := cross x (legal.1 _ hp xp) ne
      exact ⟨U.erase c,(Finset.erase_subset _ _).trans (legal.1 _ hu),
        fun e => miss (Finset.mem_erase.mp e).2,
        by rw [Finset.card_erase_of_mem cu];omega,meet hu cu⟩
    · have eq : P.erase c∩Q.erase c=(P∩Q).erase c := by ext; simp only [Finset.mem_inter,Finset.mem_erase]; tauto
      rw [eq,Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨pc,qc⟩)]
      exact shape (l:=1) (by omega) (by omega)
    · rw [Nat.mul_comm]; omega
  rw [←Finset.sum_filter_add_sum_filter_not A (fun S => c∈S),middle,ite_eq_right vm.ne,Nat.add_mul]
  exact Nat.add_le_add root rem

#print axioms rooted
#print axioms unrooted
end JSP233.CrowdedWindow
