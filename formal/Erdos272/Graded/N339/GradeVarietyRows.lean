module

public import Erdos272.Graded.N339.GradeVarietyPack

@[expose] public section
namespace JSP233.GradeVariety
open StarCompletion APGeometry APCount41 SourceBridge208 GradeOrbit
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d p x y z a b c v : ℤ} {S T P : Finset ℤ} {E n t : ℕ}
    {A : Finset (Finset ℤ)}

private theorem double (ab : a≠b) (i : a∈P) (j : b∈P) (k : c∈P)
    (two : P.card≤2) : c=a ∨ c=b := by
  by_cases ca : c=a
  · exact .inl ca
  right
  have bound : (P.erase a).card≤1 := by rw [Finset.card_erase_of_mem i];omega
  exact Finset.card_le_one.mp bound _ (Finset.mem_erase.mpr ⟨ca,k⟩)
    _ (Finset.mem_erase.mpr ⟨ab.symm,j⟩)

/-- An intersecting family of one- or two-element sets is a star or
is supported on at most three points. -/
theorem rows (M : Finset ℤ → Finset ℤ) (r : Finset ℤ → ℤ)
    (two : ∀ S∈A,(M S).card≤2) (own : ∀ S∈A,r S∈M S)
    (meet : ∀ S∈A,∀ T∈A,∃ z,z∈M S ∧ z∈M T) :
    (∃ u,∀ S∈A,u∈M S) ∨ ∃ D : Finset ℤ,D.card≤3 ∧ ∀ S∈A,r S∈D := by
  by_cases common : ∃ u,∀ S∈A,u∈M S
  · exact .inl common
  push Not at common
  obtain ⟨S,s,_⟩ := common 0
  let a := r S
  obtain ⟨T,t,at'⟩ := common a
  obtain ⟨b,bs,bt⟩ := meet S s T t
  have ab : a≠b := by rintro rfl;contradiction
  obtain ⟨U,u,bu⟩ := common b
  obtain ⟨e,es,eu⟩ := meet S s U u
  have au : a∈M U := by
    rcases double ab (own S s) bs es (two S s) with rfl|rfl
    · exact eu
    contradiction
  obtain ⟨c,ct,cu⟩ := meet T t U u
  have bc : b≠c := by rintro rfl;contradiction
  have ac : a≠c := by rintro rfl;contradiction
  refine .inr ⟨{a,b,c},(Finset.card_insert_le ..).trans
    (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp))),?_⟩
  intro V v
  obtain ⟨x,xs,xv⟩ := meet S s V v
  obtain ⟨y,yt,yv⟩ := meet T t V v
  obtain ⟨z,zu,zv⟩ := meet U u V v
  have dx := double ab (own S s) bs xs (two S s)
  have dy := double bc bt ct yt (two T t)
  have dz := double ac au cu zu (two U u)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_cases h : x=y
  · have xz : x≠z := by grind
    have := double xz xv zv (own V v) (two V v)
    grind
  have := double h xv yv (own V v) (two V v)
  grind

def residues (d : ℤ) (S : Finset ℤ) := S.image (·%d)

theorem own (tag : Tag E d S x) : x%d∈residues d S := by
  have h : x∈line S d x := tag.2.elim (fun t => t.1) (fun t => t.1)
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp h).1

theorem two (tag : Tag E d S x) : (residues d S).card≤2 := by
  let M := residues d (others S d x)
  have sub : residues d S⊆insert (x%d) M := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    by_cases dv : d∣y-x
    · exact Finset.mem_insert.mpr (.inl (Int.modEq_iff_dvd.mpr dv).symm)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
      ⟨hy,fun k => dv (Finset.mem_filter.mp k).2⟩)))
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans tag.1)))

theorem meet (law : Legal (Ground n) A) (f : Finset ℤ → ℤ)
    (tags : ∀ S∈A,Tag E d S (f S)) (S) (s : S∈A) (T) (t : T∈A) :
    ∃ z,z∈residues d S ∧ z∈residues d T := by
  by_cases h : S=T
  · subst T;exact ⟨_,own (tags S s),own (tags S s)⟩
  obtain ⟨z,hz⟩ := isAP_nonempty (law.2 S s T t h)
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
  exact ⟨z%d,Finset.mem_image_of_mem _ a,Finset.mem_image_of_mem _ b⟩

end
end JSP233.GradeVariety
