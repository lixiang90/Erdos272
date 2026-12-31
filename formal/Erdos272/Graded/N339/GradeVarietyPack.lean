module

public import Erdos272.Graded.N339.GradeVariety

@[expose] public section
namespace JSP233.GradeVariety
open StarCompletion APGeometry APCount41 SourceBridge208 GradeOrbit
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d p x y z a b c v : ℤ} {S T P : Finset ℤ} {E n t : ℕ}
    {A : Finset (Finset ℤ)}

def interior (d : ℤ) (S : Finset ℤ) (x : ℤ) :=
  (line S d x).filter fun z => z-d∈S ∧ z+d∈S

private theorem many (hd : 0<d) (tag : Tag E d S x) :
    E-2≤(interior d S x).card := by
  have aux (v : ℤ) (sg : v=d ∨ v= -d) (h : Ticket E v (line S d x) x) :
      E-2≤(interior d S x).card := by
    obtain ⟨k,k2,ke,_,run⟩ := h.2.2
    have a : (Finset.Ico (k+1) (k+E-1)).card≤(interior d S x).card := by
      refine Finset.card_le_card_of_injOn (fun i => x+v*i) ?_ ?_
      · intro i hi
        obtain ⟨l,r⟩ := Finset.mem_Ico.mp hi
        have left := (Finset.mem_filter.mp (run (i-1) (by omega) (by omega))).1
        have right := (Finset.mem_filter.mp (run (i+1) (by omega) (by omega))).1
        rw [mul_sub,mul_one,←add_sub_assoc] at left
        rw [mul_add,mul_one,←add_assoc] at right
        refine Finset.mem_filter.mpr ⟨run i (by omega) (by omega),?_⟩
        rcases sg with rfl|rfl
        · exact ⟨left,right⟩
        rw [sub_neg_eq_add] at left
        rw [←sub_eq_add_neg] at right
        exact ⟨right,left⟩
      intro i _ j _ eq
      exact mul_left_cancel₀ (by omega : v≠0) (add_left_cancel eq)
    rw [Int.card_Ico] at a
    omega
  exact tag.2.elim (aux d (.inl rfl)) (aux (-d) (.inr rfl))

/-- Three common consecutive line sites, together with a point off
the line, require two different off-line sites in the intersection. -/
private theorem separate (law : IsAP (S∩T)) (hd : 0<d)
    (few : (others S d x).card≤1) (off : y∈others S d x) (yt : y∈T)
    (zs : z∈interior d S x) (zt : z∈interior d T a) : False := by
  obtain ⟨u,p,r,_⟩ := (isAP_iff_exists_APAt _).mp law
  obtain ⟨m,l,h⟩ := Finset.mem_filter.mp zs
  obtain ⟨v,i,j⟩ := Finset.mem_filter.mp zt
  have dz := (Finset.mem_filter.mp m).2
  have mid := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp m).1,(Finset.mem_filter.mp v).1⟩
  have low := Finset.mem_inter.mpr ⟨l,i⟩
  have high := Finset.mem_inter.mpr ⟨h,j⟩
  have dv : u∣d := by simpa using apAt_dvd_sub r mid high
  obtain ⟨ys,out⟩ := Finset.mem_sdiff.mp off
  have ne : u≠d := by
    rintro rfl
    have e := apAt_dvd_sub r mid (Finset.mem_inter.mpr ⟨ys,yt⟩)
    exact out (Finset.mem_filter.mpr ⟨ys,by simpa using dvd_add e dz⟩)
  have hu := r.1
  have lt := lt_of_le_of_ne (Int.le_of_dvd hd dv) ne
  have add (w : ℤ) (inw : w∈S∩T) (big : w+u≤z+d) (dw : d∣w-x) :
      w+u∈others S d x := by
    have inside := apAt_fill r inw high (by omega : w≤w+u) big (by simp)
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp inside).1,fun mem => ?_⟩
    have du := dvd_sub (Finset.mem_filter.mp mem).2 dw
    rw [show w+u-x-(w-x)=u by omega] at du
    exact (not_le.mpr lt) (Int.le_of_dvd hu du)
  have dl : d∣z-d-x := by rw [sub_right_comm];exact dvd_sub dz (dvd_refl d)
  have := Finset.card_le_one.mp few _ (add _ low (by omega) dl) _ (add _ mid (by omega) dz)
  omega

theorem pack (law : Legal (Ground n) A) (hd : 0<d) (lo : 3≤E)
    (f : Finset ℤ → ℤ) (tags : ∀ S∈A,Tag E d S (f S))
    (off : ∀ S∈A,y∈others S d (f S)) : A.card≤n/(E-2) := by
  let H (S : Finset ℤ) := interior d S (f S)
  have pair : (A : Set (Finset ℤ)).PairwiseDisjoint H := by
    intro S s T t ne
    exact Finset.disjoint_left.mpr fun _ h k => separate (law.2 S s T t ne) hd
      (tags S s).1 (off S s) (Finset.mem_sdiff.mp (off T t)).1 h k
  have inc : A.biUnion H⊆Ground n := by
    intro z hz
    obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp hz
    exact law.1 S hs (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  apply (Nat.le_div_iff_mul_le (by omega : 0<E-2)).mpr
  calc
    A.card*(E-2) = ∑ _S∈A,(E-2) := by simp
    _ ≤ ∑ S∈A,(H S).card := Finset.sum_le_sum fun S s => many hd (tags S s)
    _ = (A.biUnion H).card := (Finset.card_biUnion pair).symm
    _ ≤ n := (Finset.card_le_card inc).trans_eq (ground_card _)

end
end JSP233.GradeVariety
