module

public import Erdos272.Graded.N400.GradeBudget
import all Erdos272.Counting.N707.PrefixCost

@[expose] public section
namespace JSP233.GradeMass
open StarCompletion FirstSparseCut20258 PrivatePairExistence SourceBridge208
open GradeWindow Density41
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

def rows (N p u : ℕ) := p*(u*(N+41)+318)-p.choose 2*u

def joint (N m p q j : ℕ) := rows N j m+rows N (p-j) (q-j)

def meets (A : Finset (Finset ℤ)) (P : Finset ℤ) := ∀ S∈A,(S∩P).Nonempty

theorem meets_of_mem {N : ℕ} {F : Finset (Finset ℤ)} {P : Finset ℤ}
    (law : Legal (Ground N) F) (hp : P∈F) (ne : P.Nonempty) : meets F P := by
  intro S hs
  by_cases eq : S=P
  · simpa [eq] using ne
  exact isAP_nonempty (law.2 S hs P hp eq)

/-- Charge the common part and the two differences. The secondary
transversals need only exist on the common part. They may come from
outside A, which allows erasing a common point in a larger family. -/
theorem Price.split {N p q u m e : ℕ} {A : Finset (Finset ℤ)} {P Q : Finset ℤ}
    (a : Price N m e) (hu : u≤m) (hq' : q≤m) (law : Legal (Ground N) A)
    (ps : P⊆Ground N) (qs : Q⊆Ground N) (hp : meets A P) (hq : meets A Q)
    (sp : P.card≤p) (sq : Q.card≤q) (limit : p≤N)
    (second : ∀ x∈P∩Q, ∃ V⊆Ground N,x∉V ∧ V.card≤u ∧ meets A V) :
    mass A≤joint e u p q (P∩Q).card := by
  let J := P∩Q
  let pred := fun S : Finset ℤ => (S∩J).Nonempty
  let D := A.filter (fun S => ¬pred S)
  let f := fun S => min 5 (Defect S)
  have pj : J⊆P := Finset.inter_subset_left
  have qj : J⊆Q := Finset.inter_subset_right
  have covered : (∑ S∈A.filter pred,f S)≤rows e J.card u := by
    apply Nat.le_sub_of_add_le
    apply a.table hu law (Finset.filter_subset _ _) (pj.trans ps)
      (fun _ hs => (Finset.mem_filter.mp hs).2) le_rfl ((Finset.card_le_card pj).trans (sp.trans limit))
    intro x hx
    obtain ⟨V,hv,out,sz,hit⟩ := second x hx
    exact ⟨V,hv,out,sz,fun _ hs => hit _ (Finset.mem_filter.mp hs).1⟩
  have away {V S} (hv : meets A V) (hs : S∈D) : (S∩(V\J)).Nonempty := by
    obtain ⟨h,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨x,hx⟩ := hv S h
    obtain ⟨s,v⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨s,Finset.mem_sdiff.mpr ⟨v,fun e =>
      out ⟨x,Finset.mem_inter.mpr ⟨s,e⟩⟩⟩⟩⟩
  have rest : (∑ S∈D,f S)≤rows e (p-J.card) (q-J.card) := by
    apply Nat.le_sub_of_add_le
    apply a.table ((Nat.sub_le ..).trans hq') law (Finset.filter_subset _ _) (Finset.sdiff_subset.trans ps)
      (fun _ hs => away hp hs) ((Finset.card_sdiff_of_subset pj).le.trans
        (Nat.sub_le_sub_right sp _)) (by omega)
    intro x hx
    have miss : x∉Q\J := fun hy => (Finset.mem_sdiff.mp hx).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩)
    exact ⟨Q\J,Finset.sdiff_subset.trans qs,miss,(Finset.card_sdiff_of_subset qj).le.trans
      (Nat.sub_le_sub_right sq _),fun _ hs => away hq hs⟩
  change (∑ S∈A,f S)≤_
  rw [←Finset.sum_filter_add_sum_filter_not A pred f]
  exact Nat.add_le_add covered rest

theorem split_pair {N p q u : ℕ} {A : Finset (Finset ℤ)} {P Q : Finset ℤ}
    (hi : N≤720) (law : Legal (Ground N) A)
    (ps : P⊆Ground N) (qs : Q⊆Ground N) (hp : meets A P) (hq : meets A Q)
    (sp : P.card≤p) (sq : Q.card≤q) (limit : p≤N)
    (second : ∀ x∈P∩Q, ∃ V⊆Ground N,x∉V ∧ V.card≤u ∧ meets A V) :
    mass A≤joint N u p q (P∩Q).card :=
  (Price.usual (m:=u+q) hi).split (by omega) (by omega) law ps qs hp hq sp sq limit second

/-- Applied to a shortest member and one transversal omitting a
point on it, the same split recovers the ordinary prefix inequality. -/
theorem Price.simple {N m e v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ}
    (a : Price N m e) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hp : P∈F) (pos : 2≤P.card) (sp : P.card≤v) (vm : v≤m) :
    mass F≤PrefixCost.ordinary e m v := by
  have sparse := cut.sparse
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<P.card by omega)
  obtain ⟨Q,q,miss,sq⟩ := cut.crooked z (law.1 P hp hz)
  have hq := (Finset.mem_filter.mp q).1
  have hit := isAP_nonempty (law.2 _ hp _ hq (by rintro rfl; exact miss hz))
  have le : mass F≤joint e m v m (P∩Q).card := by
    apply a.split le_rfl le_rfl law (law.1 _ hp) (law.1 _ hq)
      (meets_of_mem law hp ⟨z,hz⟩) (meets_of_mem law hq (hit.mono Finset.inter_subset_right))
      sp sq (by omega)
    intro x hx
    have xp := (Finset.mem_inter.mp hx).1
    obtain ⟨U,u,out,low⟩ := cut.crooked x (law.1 P hp xp)
    have hu := (Finset.mem_filter.mp u).1
    exact ⟨U,law.1 _ hu,out,low,meets_of_mem law hu
      ((isAP_nonempty (law.2 _ hp _ hu (by rintro rfl; exact out xp))).mono
        Finset.inter_subset_right)⟩
  let j := (P∩Q).card
  have more : 1≤j := Finset.card_pos.mpr hit
  have lt : j<v := lt_of_lt_of_le (Finset.card_lt_card
    (show P∩Q ⊂ P from ⟨Finset.inter_subset_left,fun h => miss (Finset.mem_inter.mp (h hz)).2⟩)) sp
  have bound := a.width
  have row {i b : ℕ} (cap : i≤v) : i.choose 2*b≤ i*(b*(e+41)+318) := by
    have h : i.choose 2≤ i*(e+41) := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (by omega))
    apply (Nat.mul_le_mul_right b h).trans
    rw [Nat.mul_assoc,Nat.mul_comm (e+41)]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have a₁ := row (b:=m) lt.le
  have a₂ := row (b:=m-j) (Nat.sub_le v j)
  have sum := PrefixCost.join more lt vm (show 2*m≤e+41 by omega)
  apply le.trans
  change rows e j m+rows e (v-j) (m-j)≤_
  unfold rows PrefixCost.ordinary
  omega

theorem overlap {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P Q : Finset ℤ}
    (hi : N≤720) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hp : P∈F) (hq : Q∈F) (np : P.Nonempty) (nq : Q.Nonempty) :
    mass F≤joint N m P.card Q.card (P∩Q).card := by
  have hit := meets_of_mem law hp np
  apply split_pair hi law (law.1 _ hp) (law.1 _ hq) hit (meets_of_mem law hq nq)
    le_rfl le_rfl ((Finset.card_le_card (law.1 _ hp)).trans_eq (ground_card N))
  intro x hx
  obtain ⟨V,hv,out,small⟩ := cut.crooked x (law.1 P hp (Finset.mem_inter.mp hx).1)
  have mem := (Finset.mem_filter.mp hv).1
  exact ⟨V,law.1 V mem,out,small,meets_of_mem law mem ((hit V mem).mono Finset.inter_subset_left)⟩

end JSP233.GradeMass
