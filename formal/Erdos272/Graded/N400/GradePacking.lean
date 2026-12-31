module

public import Erdos272.Graded.N400.GradeShared

@[expose] public section
namespace JSP233.GradePacking
open StarCompletion APGeometry PrivatePairExistence FirstSparseCut20258 GradeWindow Density41
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Coordinates in units of (y-x)/6 for a progression containing x,y.
For length at most three there are five, for length at most four eleven. -/
private def positions (k : ℕ) : List ℤ :=
  if k=4 then [-6,0,3,6,12] else [-12,-6,-3,0,2,3,4,6,9,12,18]

def kept (k : ℕ) := if k=4 then 4 else 7

private def check (k : ℕ) :=
  let L := List.range (k-1)
  L.all fun i => L.all fun j => L.all fun r =>
    decide (i=j) || (positions k).any fun z => decide (6*((r:ℤ)-i)=z*((j:ℤ)-i))

private def marks (k : ℕ) (x y : ℤ) :=
  (positions k).toFinset.image fun z => x+z*(y-x)/6

private theorem inside {k : ℕ} (ok : k=4 ∨ k=5) {S : Finset ℤ} {x y : ℤ}
    (ne : x≠y) (ap : IsAP S) (hx : x∈S) (hy : y∈S) (small : S.card<k) :
    S⊆marks k x y := by
  obtain ⟨s,_,step,_⟩ := (isAP_iff_exists_APAt S).mp ap
  have eq := apAt_eq_range step (show S.Nonempty from ⟨x,hx⟩)
  let a := S.min' (show S.Nonempty from ⟨x,hx⟩)
  have code (u) (hu : u∈S) : ∃ i∈List.range (k-1),a+s*(i:ℤ)=u := by
    obtain ⟨i,hi,r⟩ := Finset.mem_image.mp (eq.subset hu)
    exact ⟨i,List.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),r⟩
  obtain ⟨i,hi,ex⟩ := code x hx
  obtain ⟨j,hj,ey⟩ := code y hy
  intro u hu
  obtain ⟨r,hr,eu⟩ := code u hu
  have table : check k=true := by rcases ok with rfl|rfl <;> decide +kernel
  simp only [check,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at table
  obtain ⟨z,hz,e⟩ := (table i hi j hj r hr).resolve_left (by rintro rfl; exact ne (ex.symm.trans ey))
  refine Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr hz,?_⟩
  have E : z*(a+s*j-(a+s*i))=s*((r:ℤ)-i)*6 := by
    linear_combination -s*e
  rw [←ex,←ey,←eu,E, Int.mul_ediv_cancel _ (by decide : (6:ℤ)≠0)]
  ring

variable {N k t : ℕ} {F A : Finset (Finset ℤ)}

/-- After removing at most one member the points outside a fixed small
set are disjoint, and each member has at least t-kept k of them. -/
theorem two_points (law : Legal (Ground N) F) (sub : A⊆F)
    (ok : k=4 ∨ k=5) (len : kept k<t) (least : ∀ S∈A, t≤S.card)
    {x y : ℤ} (ne : x≠y) (both : ∀ S∈A, x∈S ∧ y∈S)
    (small : ∀ S∈A, ∀ U∈A, S≠U → (S∩U).card<k) :
    A.card≤1+N/(t-kept k) := by
  let M := marks k x y
  have cap : M.card+k-1≤2*kept k+1 := by
    have b : M.card≤(positions k).length := Finset.card_image_le.trans (List.toFinset_card_le _)
    have : (positions k).length+k-1≤2*kept k+1 := by rcases ok with rfl|rfl <;> decide
    omega
  by_cases has : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp has,Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨P,hp,top⟩ := Finset.exists_max_image A (fun S => (S∩M).card) has
  let D := A.erase P
  have many (S) (hs : S∈D) : t-kept k≤(S\M).card := by
    obtain ⟨diff,h⟩ := Finset.mem_erase.mp hs
    have upper := Finset.card_le_card (show (S∩M)∪(P∩M)⊆M from
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have overlap := (Finset.card_le_card (show (S∩M)∩(P∩M)⊆S∩P from
      Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left)).trans_lt
        (small S h P hp diff)
    have := Finset.card_union_add_card_inter (S∩M) (P∩M)
    have := Finset.card_sdiff_add_card_inter S M
    have := least S h
    have best : (S∩M).card≤(P∩M).card := top S h
    omega
  have dis : (D : Set (Finset ℤ)).PairwiseDisjoint (fun S => S\M) := by
    intro S hs U hu diff
    have i := Finset.mem_of_mem_erase hs
    have j := Finset.mem_of_mem_erase hu
    have cover : S∩U⊆M := inside ok ne (law.2 _ (sub i) _ (sub j) diff)
      (Finset.mem_inter.mpr ⟨(both S i).1,(both U j).1⟩)
      (Finset.mem_inter.mpr ⟨(both S i).2,(both U j).2⟩) (small S i U j diff)
    exact Finset.disjoint_left.mpr fun z hz hw => (Finset.mem_sdiff.mp hz).2
      (cover (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hw).1⟩))
  have union : D.biUnion (fun S => S\M)⊆Ground N := Finset.biUnion_subset.mpr
    fun S hs => Finset.sdiff_subset.trans (law.1 S (sub (Finset.mem_of_mem_erase hs)))
  have size := Finset.card_le_card union
  rw [ground_card,Finset.card_biUnion dis] at size
  have paid := (Finset.sum_le_sum many).trans size
  rw [Finset.sum_const,smul_eq_mul] at paid
  have b := (Nat.le_div_iff_mul_le (by omega : 0<t-kept k)).mpr paid
  have : D.card+1=A.card := Finset.card_erase_add_one hp
  omega

theorem skip {c x : ℤ} (law : Legal (Ground N) F) (sub : A⊆CrookedMembers F)
    (root : ∀ S∈A, c∈S) (ne : x≠c) :
    (A.filter fun S => x∈S).card≤N := by
  let D := A.filter fun S => x∈S
  change D.card≤N
  by_cases has : D.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp has]; simp
  have inc : D⊆F := (Finset.filter_subset _ _).trans (sub.trans (Finset.filter_subset _ _))
  have cap := AnchorCompletion38.actual_two_point_crooked_ground_capacity (Ground N) D c x ne.symm has
    ⟨fun S hs => law.1 S (inc hs),fun S hs U hu => law.2 S (inc hs) U (inc hu)⟩
    (fun _ hs => (Finset.mem_filter.mp (sub (Finset.mem_filter.mp hs).1)).2)
    (fun _ hs => root _ (Finset.mem_filter.mp hs).1) (fun _ hs => (Finset.mem_filter.mp hs).2)
  rw [ground_card] at cap
  omega

def threshold (N m t k : ℕ) := N+m*(1+N/(t-kept k))

/-- First drop all members through a second fixed point. Then use
the m-point omitter to cover the rest by two-point families. -/
theorem large_pair {m : ℕ} {c x : ℤ} {T : Finset ℤ}
    (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (sub : A⊆CrookedMembers F) (root : ∀ S∈A, c∈S)
    (ok : k=4 ∨ k=5) (len : kept k<t) (least : ∀ S∈A, t≤S.card)
    (ne : x≠c) (many : threshold N m t k<A.card) :
    ∃ S∈A, ∃ U∈A, x∉S ∧ x∉U ∧ S≠U ∧ k≤(S∩U).card := by
  by_contra! no
  let D := A.filter fun S => x∉S
  let row (y : ℤ) := D.filter fun S => y∈S
  have inc : D⊆F := (Finset.filter_subset _ _).trans (sub.trans (Finset.filter_subset _ _))
  have entry {S} (hs : S∈D) := Finset.mem_filter.mp hs
  have cov : D⊆T.biUnion row := by
    intro S hs
    have diff : S≠T := fun eq => cut.misses (eq ▸ root S (entry hs).1)
    obtain ⟨y,hy⟩ := isAP_nonempty (law.2 S (inc hs) T (actual_sparse_membership.mp cut.omitter).1 diff)
    exact Finset.mem_biUnion.mpr ⟨y,(Finset.mem_inter.mp hy).2,Finset.mem_filter.mpr
      ⟨hs,(Finset.mem_inter.mp hy).1⟩⟩
  have bound (y) (hy : y∈T) : (row y).card≤1+N/(t-kept k) := by
    have mem {S} (hs : S∈row y) := entry (Finset.mem_filter.mp hs).1
    exact two_points law ((Finset.filter_subset _ _).trans inc) ok len
      (fun _ h => least _ (mem h).1) (show c≠y by rintro rfl; exact cut.misses hy)
      (fun _ h => ⟨root _ (mem h).1,(Finset.mem_filter.mp h).2⟩)
      (fun _ h _ g => no _ (mem h).1 _ (mem g).1 (mem h).2 (mem g).2)
  have count := (Finset.card_le_card cov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound))
  rw [Finset.sum_const,smul_eq_mul,cut.size] at count
  have eq : (A.filter fun S => x∈S).card+D.card=A.card := Finset.card_filter_add_card_filter_not _
  exact many.not_ge (eq.symm.le.trans (Nat.add_le_add (skip law sub root ne) count))

end JSP233.GradePacking
