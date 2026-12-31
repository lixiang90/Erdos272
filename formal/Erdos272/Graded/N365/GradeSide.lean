module

public import Erdos272.Graded.N365.GradeThird

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

/-- For a run using just one off-line site, that site is the midpoint.
At fixed midpoint both choices of endpoint determine the triple. -/
private theorem midpoint {A : Arc S Q} (f : A.sites d p={x}) :
    ∃ a∈line S d p, ∃ b∈line S d p, a<x ∧ x<b ∧ b=2*x-a ∧ Q={a,x,b} := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (show x∈A.sites d p by rw [f];simp)
  have s : A.outside d p={j} := by
    ext t
    rw [←A.site_iff,f]
    simp only [Finset.mem_singleton,A.strict.injective.eq_iff]
  obtain ⟨l,r,v,w⟩ := A.bounds hj hj (by simp [s])
  have n := A.long
  have q : A.q=2 := by omega
  have c : A.i=1 := by
    have h := A.cop
    rw [q,show Indices 2={1} by decide +kernel] at h
    exact Finset.mem_singleton.mp h
  have hit {i : ℤ} (lo : 0 ≤ i) (hi : i ≤ (A.q:ℤ)) (ne : i ≠ j) : A.atIndex i∈line S d p :=
    Finset.mem_filter.mpr ⟨A.sub _ lo hi,A.onSite lo hi (by rwa [s,Finset.mem_singleton])⟩
  refine ⟨_,hit (i:=0) (by omega) (by omega) (by omega),_,hit (i:=2) (by omega) (by omega)
    (by omega),A.strict (by omega),A.strict (by omega),?_,A.triple.trans ?_⟩
  · rw [show j=1 by omega]
    unfold Arc.atIndex
    ring
  rw [c,q,show j=1 by omega]
  simp [Arc.atIndex]

theorem single (S : Finset ℤ) (d p x : ℤ) :
    (bucket S d p {x}).card≤(line S d p).card/2 := by
  let left := fun a => ({a,x,2*x-a} : Finset ℤ)
  let right := fun b => ({2*x-b,x,b} : Finset ℤ)
  let V := line S d p
  have l : bucket S d p {x}⊆(V.filter (·<x)).image left := by
    intro Q h
    obtain ⟨_,A,f⟩ := Finset.mem_filter.mp h
    obtain ⟨a,t,b,_,low,_,eq,rfl⟩ := midpoint f
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨t,low⟩,by rw [eq]⟩
  have r : bucket S d p {x}⊆(V.filter (fun a => ¬a<x)).image right := by
    intro Q h
    obtain ⟨_,A,f⟩ := Finset.mem_filter.mp h
    obtain ⟨a,_,b,t,_,high,eq,rfl⟩ := midpoint f
    refine Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨t,by omega⟩,?_⟩
    unfold right
    rw [show 2*x-b=a by omega]
  have both := Nat.add_le_add ((Finset.card_le_card l).trans Finset.card_image_le)
    ((Finset.card_le_card r).trans Finset.card_image_le)
  rw [Finset.card_filter_add_card_filter_not] at both
  change _≤V.card/2
  omega

theorem base (S : Finset ℤ) (d p : ℤ) :
    bucket S d p ∅⊆Covered (line S d p) := by
  intro Q h
  obtain ⟨m,A,f⟩ := Finset.mem_filter.mp h
  have empty : A.outside d p=∅ := Finset.card_eq_zero.mp (by rw [←A.cardinal,f,Finset.card_empty])
  let R := (Finset.Icc (0:ℤ) A.q).image A.atIndex
  have sub : R⊆line S d p := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨A.sub _ l r,A.onSite l r (by simp [empty])⟩
  have inside {j : ℤ} (a : 0≤j) (b : j≤A.q) : A.atIndex j∈R :=
    Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨a,b⟩)
  have left : A.base∈R := by simpa [Arc.atIndex] using inside (j:=0) le_rfl (by omega)
  have inc : Q⊆R := by
    have i := Finset.mem_range.mp (Finset.mem_filter.mp A.cop).1
    exact A.triple.le.trans (Finset.insert_subset_iff.mpr ⟨left,
      Finset.insert_subset_iff.mpr ⟨inside (j:=A.i) (by omega) (by omega),
        Finset.singleton_subset_iff.mpr (inside (j:=A.q) (by omega) le_rfl)⟩⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨inc.trans sub,
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp m).1).2⟩,R,?_,inc,sub⟩
  refine ⟨A.step,A.base,A.pos,A.base,A.atIndex A.q,?_,left⟩
  intro t
  constructor
  · intro ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
    have := A.strict.monotone l
    exact ⟨by simpa [Arc.atIndex] using this,A.strict.monotone r,by simp [Arc.atIndex]⟩
  rintro ⟨l,r,j,hj⟩
  have t0 : A.atIndex 0=A.base := by simp [Arc.atIndex]
  have eq : t=A.atIndex j := by unfold Arc.atIndex;rw [mul_comm];omega
  rw [eq] at l r ⊢
  rw [←t0] at l
  exact inside (A.strict.le_iff_le.mp l) (A.strict.le_iff_le.mp r)

end
end JSP233.GradeOrbit
