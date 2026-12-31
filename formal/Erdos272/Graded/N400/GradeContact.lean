module

public import Erdos272.Counting.N750.SpanJoint

@[expose] public section
namespace JSP233.GradeContact
open StarCompletion APGeometry APCount41 MarkedPairCount20258
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n d a b k o D h : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}

def fibre (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) (x : ℤ) :=
  A.filter fun S => x∈S\P S

def overlap (a b k o w : ℕ) :=
  k*o+min (o*w/(a+1)) (2*o+o*b/(a+1))

/-- For a fixed mark, count the cores meeting T. Cores meeting its core
lie on one line. Those missing both endpoints lie wholly inside. -/
theorem contacts (sub : ∀ S∈A,P S⊆Ground n) (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S))
    (size : ∀ S∈A,a+1≤(P S).card) (top : ∀ S∈A,(P S).card≤b)
    (few : ∀ S∈A,(S\P S).card≤k)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤o)
    (x : ℤ) (T) (ht : T∈A) :
    ((fibre A P x).filter fun S => (T∩P S).Nonempty).card≤overlap a b k o ((n-1)/d+1) := by
  let X := fibre A P x
  have inc : X⊆A := Finset.filter_subset _ _
  have cap (t : ℤ) : (X.filter fun S => t∈P S).card≤o := by
    apply (Finset.card_le_card ?_).trans (pair t x)
    intro S hs
    obtain ⟨m,i⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inc m,i⟩,(Finset.mem_filter.mp m).2⟩
  have pack {C : Finset (Finset ℤ)} (sc : C⊆X) (U : Finset ℤ) (all : ∀ S∈C,P S⊆U) :
      C.card≤o*U.card/(a+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    calc
      _ = ∑ _S∈C,(a+1) := by simp
      _ ≤ ∑ S∈C,(P S).card := Finset.sum_le_sum fun S hs => size S (inc (sc hs))
      _ ≤ _ := ResidualPool208.incidence_capacity C U P o all
        (fun t _ => (Finset.card_le_card (Finset.filter_subset_filter _ sc)).trans (cap t))
  let B := X.filter fun S => (P T∩P S).Nonempty
  have sb : B⊆X := Finset.filter_subset _ _
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le
    (X.filter fun S => ((T\P T)∩P S).Nonempty) B).trans (Nat.add_le_add
      ((hits X (T\P T) P (fun t _ => cap t)).trans (Nat.mul_le_mul_right _ (few T ht))) ?_))
  · intro S hs
    obtain ⟨m,y,hy⟩ := Finset.mem_filter.mp hs
    obtain ⟨yt,ys⟩ := Finset.mem_inter.mp hy
    by_cases yp : y∈P T
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,y,Finset.mem_inter.mpr ⟨yp,ys⟩⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,y,Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨yt,yp⟩,ys⟩⟩)
  have ne := Finset.card_pos.mp (show 0<(P T).card by have := size T ht; omega)
  obtain ⟨p,ap⟩ := step T ht
  obtain ⟨l,low⟩ := low_spec ne
  obtain ⟨r,high⟩ := high_spec ne
  refine le_min ((pack sb (line n d (Low (P T))) ?_).trans (Nat.div_le_div_right
    (Nat.mul_le_mul_left o (line_card (sub T ht l))))) ?_
  · intro S hs y hy
    obtain ⟨_,z,hz⟩ := Finset.mem_filter.mp hs
    obtain ⟨zt,zs⟩ := Finset.mem_inter.mp hz
    obtain ⟨q,aq⟩ := step S (inc (sb hs))
    exact Finset.mem_filter.mpr ⟨sub S (inc (sb hs)) hy,by
      rw [show y-Low (P T)=y-z+(z-Low (P T)) by omega]
      exact dvd_add (apAt_dvd_sub aq zs hy) (apAt_dvd_sub ap l zt)⟩
  let E : Finset ℤ := {Low (P T),High (P T)}
  have points : E.card≤2 := (Finset.card_insert_le ..).trans (by rw [Finset.card_singleton])
  let C := B.filter fun S => ¬(E∩P S).Nonempty
  have sc : C⊆B := Finset.filter_subset _ _
  have small : C.card≤o*b/(a+1) := by
    apply (pack (sc.trans sb) (P T) ?_).trans (Nat.div_le_div_right (Nat.mul_le_mul_left o (top T ht)))
    intro S hs y hy
    obtain ⟨m,miss⟩ := Finset.mem_filter.mp hs
    obtain ⟨_,z,hz⟩ := Finset.mem_filter.mp m
    obtain ⟨zt,zs⟩ := Finset.mem_inter.mp hz
    obtain ⟨q,aq⟩ := step S (inc (sb m))
    have lo : Low (P T)≤y := by
      by_contra! lt
      exact miss ⟨_,Finset.mem_inter.mpr ⟨show Low (P T)∈E by simp [E],
        apAt_fill aq hy zs lt.le (low z zt) (by
          rw [show Low (P T)-y=Low (P T)-z+(z-y) by omega]
          exact dvd_add (apAt_dvd_sub ap zt l) (apAt_dvd_sub aq hy zs))⟩⟩
    have hi : y≤High (P T) := by
      by_contra! lt
      exact miss ⟨_,Finset.mem_inter.mpr ⟨show High (P T)∈E by simp [E],
        apAt_fill aq zs hy (high z zt) lt.le (apAt_dvd_sub ap zt r)⟩⟩
    apply apAt_fill ap l r lo hi
    rw [show y-Low (P T)=y-z+(z-Low (P T)) by omega]
    exact dvd_add (apAt_dvd_sub aq zs hy) (apAt_dvd_sub ap l zt)
  have eq := Finset.card_filter_add_card_filter_not (s:=B) (fun S => (E∩P S).Nonempty)
  rw [←eq]
  exact Nat.add_le_add ((hits B E P (fun t _ =>
    (Finset.card_le_card (Finset.filter_subset_filter _ sb)).trans (cap t))).trans
    (Nat.mul_le_mul_right o points)) small

/-- Compare one large fibre with the whole population avoiding its mark.
The remaining marks in a row can each meet at most D+h columns. -/
theorem average {L : ℕ}
    (meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty) (few : ∀ S∈A,(S\P S).card≤k)
    (depth : ∀ t,(A.filter (fun S => t∈P S)).card≤D)
    (outer : ∀ x,(fibre A P x).card≤h)
    (x : ℤ) (eq : (fibre A P x).card=h)
    (cap : ∀ T∈A,((fibre A P x).filter fun S => (T∩P S).Nonempty).card≤L) :
    (h-L)*A.card≤(h-L)*(D+h)+h*((k-1)*(D+h-1)) := by
  let X := fibre A P x
  let B := A.filter fun T => x∉T
  have sub : B⊆A := Finset.filter_subset _ _
  have atPoint (y : ℤ) : (A.filter fun S => y∈S).card≤D+h := by
    refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ (fibre A P y)).trans
      (Nat.add_le_add (depth y) (outer y)))
    intro S hs
    obtain ⟨m,j⟩ := Finset.mem_filter.mp hs
    by_cases i : y∈P S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,i⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,Finset.mem_sdiff.mpr ⟨j,i⟩⟩)
  let Y := fun S => (S\P S).erase x
  have count := rectangle X B (fun S T => (Y S∩T).Nonempty) (fun T S => (T∩P S).Nonempty)
    (l:=(k-1)*(D+h-1)) (r:=L) (by
      intro S hs T ht
      obtain ⟨y,hy⟩ := meet S (Finset.mem_filter.mp hs).1 T (sub ht)
      obtain ⟨ys,yt⟩ := Finset.mem_inter.mp hy
      by_cases yp : y∈P S
      · exact .inr ⟨_,Finset.mem_inter.mpr ⟨yt,yp⟩⟩
      have neq : y≠x := by rintro rfl; exact (Finset.mem_filter.mp ht).2 yt
      exact .inl ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
        ⟨neq,Finset.mem_sdiff.mpr ⟨ys,yp⟩⟩,yt⟩⟩) (by
      intro S hs
      obtain ⟨m,j⟩ := Finset.mem_filter.mp hs
      have size : (Y S).card≤k-1 := by
        rw [show Y S=(S\P S).erase x from rfl,Finset.card_erase_of_mem j]
        exact Nat.sub_le_sub_right (few S m) _
      refine (hits B (Y S) id (v:=D+h-1) ?_).trans (Nat.mul_le_mul_right _ size)
      intro y hy
      have strict := Finset.card_lt_card (show B.filter (fun T => y∈id T) ⊂ A.filter (fun T => y∈T) from
        ⟨Finset.filter_subset_filter _ sub,fun incl =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (incl (Finset.mem_filter.mpr
            ⟨m,(Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2).1⟩))).1).2 (Finset.mem_sdiff.mp j).1⟩)
      exact Nat.le_sub_one_of_lt (strict.trans_le (atPoint y))) (fun T ht => cap T (sub ht))
  have b : (h-L)*B.card≤h*((k-1)*(D+h-1)) := by
    change X.card=h at eq
    rw [eq,Nat.mul_comm B.card L] at count
    rw [Nat.sub_mul]; omega
  have split := Finset.card_filter_add_card_filter_not (s:=A) (fun S => x∈S)
  have le : A.card≤D+h+B.card := split.symm.le.trans (Nat.add_le_add_right (atPoint x) _)
  exact (Nat.mul_le_mul_left _ le).trans (by rw [Nat.mul_add]; exact Nat.add_le_add_left b _)

end JSP233.GradeContact
