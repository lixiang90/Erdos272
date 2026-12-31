module

public import Erdos272.Graded.N339.GradeVarietyRows

@[expose] public section
namespace JSP233.GradeVariety
open StarCompletion APGeometry APCount41 SourceBridge208 GradeOrbit
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d p x y z a b c v : ℤ} {S T P : Finset ℤ} {E n t : ℕ}
    {A : Finset (Finset ℤ)}

private theorem fixed (law : Legal (Ground n) A) (pos : 0<t) (f : Finset ℤ → ℤ)
    (tags : ∀ S∈A,Tag E t S (f S)) {r : ℤ}
    (same : ∀ S∈A,f S%(t:ℤ)=r) : A.card≤2*((n-1)/t-E) := by
  let H (v : ℤ) := A.filter fun S => Ticket E v (line S t (f S)) (f S)
  have each (v : ℤ) (sg : v=(t:ℤ) ∨ v= -(t:ℤ)) : (H v).card≤(n-1)/t-E := by
    have sub : H v⊆A := Finset.filter_subset _ _
    exact per_side ⟨fun S h => law.1 S (sub h),fun S h T k => law.2 S (sub h) T (sub k)⟩
      pos sg f (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => same _ (sub h))
  have sub : A⊆H t∪H (-(t:ℤ)) := by
    intro S s
    rcases (tags S s).2 with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨s,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨s,h⟩)
  rw [two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (each _ (.inl rfl)) (each _ (.inr rfl))))

private theorem satellite (law : Legal (Ground n) A) (pos : 0<t) (lo : 3≤E)
    (f : Finset ℤ → ℤ) (tags : ∀ S∈A,Tag E t S (f S)) {r : ℤ}
    (star : ∀ S∈A,r∈residues t S) (diff : ∀ S∈A,f S%(t:ℤ)≠r) :
    A.card≤max (2*((n-1)/t-E)) (n/(E-2)) := by
  by_cases mono : ∃ q,∀ S∈A,f S%(t:ℤ)=q
  · obtain ⟨q,h⟩ := mono
    exact le_max_of_le_left (fixed law pos f tags h)
  push Not at mono
  have exists_pt (S) (s : S∈A) : ∃ y,y∈others S t (f S) ∧ y%(t:ℤ)=r := by
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp (star S s)
    refine ⟨y,Finset.mem_sdiff.mpr ⟨hy,?_⟩,e⟩
    intro h
    exact diff S s (Eq.trans (Int.modEq_iff_dvd.mpr (Finset.mem_filter.mp h).2) e)
  choose! y hy using exists_pt
  have force (S) (s : S∈A) (z) (hz : z∈S) (ne : z%(t:ℤ)≠f S%(t:ℤ)) : z=y S := by
    apply Finset.card_le_one.mp (tags S s).1 _ _ _ (hy S s).1
    exact Finset.mem_sdiff.mpr ⟨hz,fun h => ne (Int.modEq_iff_dvd.mpr (Finset.mem_filter.mp h).2).symm⟩
  have equal (S) (s : S∈A) (T) (k : T∈A) (ne : f S%(t:ℤ)≠f T%(t:ℤ)) : y S=y T := by
    obtain ⟨z,hz⟩ := isAP_nonempty (law.2 S s T k (by rintro rfl;exact ne rfl))
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
    by_cases h : z%(t:ℤ)=f S%(t:ℤ)
    · have e := force T k z b (h ▸ ne : z%(t:ℤ)≠f T%(t:ℤ))
      rw [e,(hy T k).2] at h
      exact (diff S s h.symm).elim
    have e := force S s z a h
    exact e.symm.trans (force T k z b (by rw [e,(hy S s).2]; exact (diff T k).symm))
  obtain ⟨S,s,_⟩ := mono 0
  obtain ⟨T,k,u⟩ := mono (f S%(t:ℤ))
  apply le_max_of_le_right
  apply pack (y:=y S) law (by omega : 0<(t:ℤ)) lo f tags
  intro U h
  have eq : y S=y U := by
    by_cases e : f U%(t:ℤ)=f S%(t:ℤ)
    · exact (equal S s T k u.symm).trans (equal T k U h (by rw [e];exact u))
    exact equal S s U h (Ne.symm e)
  rw [eq]
  exact (hy U h).1

def cost (n E t : ℕ) :=
  let b := 2*((n-1)/t-E)
  if t=1 then b else max (3*b) (b+n/(E-2))

theorem step (law : Legal (Ground n) A) (pos : 0<t) (lo : 3≤E)
    (all : ∀ S∈A,∃ x,Tag E t S x) : A.card≤cost n E t := by
  choose! f tags using all
  have count (q : ℤ) : (A.filter fun S => f S%(t:ℤ)=q).card≤2*((n-1)/t-E) := by
    let C := A.filter fun S => f S%(t:ℤ)=q
    have sub : C⊆A := Finset.filter_subset _ _
    exact fixed ⟨fun S h => law.1 S (sub h),fun S h T k => law.2 S (sub h) T (sub k)⟩
      pos f (fun _ h => tags _ (sub h)) (r:=q) (fun _ h => (Finset.mem_filter.mp h).2)
  unfold cost
  dsimp only
  split
  · next h => subst t;exact fixed law pos f tags (r:=0) (by simp)
  rcases rows (residues t) (fun S => f S%(t:ℤ)) (fun _ s => two (tags _ s))
    (fun _ s => own (tags _ s)) (meet law f tags) with ⟨r,star⟩|⟨D,small,cover⟩
  · let C := A.filter fun S => f S%(t:ℤ)≠r
    have sub : C⊆A := Finset.filter_subset _ _
    have b := satellite ⟨fun S h => law.1 S (sub h),fun S h T k => law.2 S (sub h) T (sub k)⟩
      pos lo f (fun _ h => tags _ (sub h)) (r:=r) (fun _ h => star _ (sub h))
      (fun _ h => (Finset.mem_filter.mp h).2)
    have bound := Nat.add_le_add (count r) b
    unfold C at bound
    rw [show (A.filter fun S => f S%(t:ℤ)=r).card+(A.filter fun S => f S%(t:ℤ)≠r).card=
      A.card from Finset.card_filter_add_card_filter_not ..] at bound
    omega
  apply le_max_of_le_left
  let H (q : ℤ) := A.filter fun S => f S%(t:ℤ)=q
  have sub : A⊆D.biUnion H := fun S s => Finset.mem_biUnion.mpr
    ⟨_,cover S s,Finset.mem_filter.mpr ⟨s,rfl⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (s:=D) (fun q _ => count q)).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ small

end
end JSP233.GradeVariety
