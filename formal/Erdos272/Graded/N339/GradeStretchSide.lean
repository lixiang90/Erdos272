module

public import Erdos272.Graded.N339.GradeStretch
import all Erdos272.Core.N712.GapCoreNear

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {E n l t : ℕ} {v x y k r h a : ℤ} {A : Finset (Finset ℤ)} {S T : Finset ℤ}

theorem Stretch.ticket (s : Stretch E v S x k r) : Ticket E v S x := by
  refine ⟨s.base,?_,k,s.gap,s.short,s.absent,?_⟩
  · intro z hz
    obtain ⟨i,_,_,e⟩ := s.all z hz
    rw [e]
    simp
  intro i lo hi
  have := s.long
  exact s.run i lo (by omega)

/-- Seen from the first exterior point, no second exterior point can
be in the interior with room for two steps of its own run. -/
private theorem gap (s : Stretch E v S x k r) (u : Stretch E v T y h a)
    (ap : IsAP (S∩T)) {j : ℤ} (eq : y=x+v*j) (lo : k≤j) (hi : j+h+1≤r) : False := by
  have hp := u.gap
  have he := u.short
  have ha := u.long
  have fill (i : ℤ) (low : 0 ≤ i) (high : i≤h+1) : y+v*i∈S := by
    rw [eq,add_assoc,←mul_add]
    exact s.run _ (by omega) (by omega)
  have yS : y∈S := by simpa using fill 0 le_rfl (by omega)
  have both (i : ℤ) (low : h ≤ i) (high : i≤h+1) : y+v*i∈S∩T :=
    Finset.mem_inter.mpr ⟨fill _ (by omega) high,u.run _ low (by omega)⟩
  obtain ⟨w,p,b,_⟩ := (isAP_iff_exists_APAt _).mp ap
  have hit := both h le_rfl (by omega)
  have dv := apAt_dvd_sub b hit (both (h+1) (by omega) le_rfl)
  rw [show y+v*(h+1)-(y+v*h)=v by ring] at dv
  apply u.absent
  refine (Finset.mem_inter.mp (GapCore.between b (Finset.mem_inter.mpr ⟨yS,u.base⟩) hit
    ?_ (show w∣y+v*(h-1)-y by simpa using dvd_mul_of_dvd_left dv (h-1)))).2
  rcases le_total 0 v with g|g
  · left
    constructor <;> linarith only [g,mul_nonneg g (show 0≤h-1 by omega)]
  right
  constructor <;> linarith only [g,mul_nonpos_of_nonpos_of_nonneg g (show 0≤h-1 by omega)]

/-- At most E possible positions near the first point and E+1
near the other end. Each position determines the entire member. -/
theorem ends {e : ℕ} (law : Legal (Ground n) A) (nz : v≠0)
    (extra : e=E+1 ∨ ∀ S∈A,∀ T∈A,3≤(S∩T).card)
    (all : ∀ S∈A,∃ x k r, Stretch E v S x k r) : A.card≤E+e := by
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp
  choose! f k r tag using all
  obtain ⟨S,hs,first⟩ := Finset.exists_min_image A (fun U => v*f U) ne
  let I := (Finset.range E).image fun i : ℕ => f S+v*(i:ℤ)
  let J := (Finset.range e).image fun i : ℕ => f S+v*(r S-i)
  have inject : Set.InjOn f (↑A) := by
    intro U hu T ht eq
    have s := (tag U hu).ticket
    rw [eq] at s
    exact unique law hu ht s (tag T ht).ticket
  have sub : A.image f⊆I∪J := by
    intro y hy
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hy
    by_cases same : S=T
    · subst T
      have := (tag S hs).gap
      have := (tag S hs).short
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨0,Finset.mem_range.mpr (by omega),by simp⟩)
    have ap := law.2 S hs T ht same
    obtain ⟨z,hz⟩ := isAP_nonempty ap
    obtain ⟨i,_,il,si⟩ := (tag S hs).all z (Finset.mem_inter.mp hz).1
    obtain ⟨p,pp,_,tp⟩ := (tag T ht).all z (Finset.mem_inter.mp hz).2
    have pp : 0≤p := by have := (tag T ht).gap;omega
    let j := i-p
    have eq : f T=f S+v*j := by unfold j; rw [mul_sub];omega
    have pos : 0≤j := by
      have fv := first T ht
      rw [eq,mul_add,←mul_assoc] at fv
      exact nonneg_of_mul_nonneg_right (by omega : 0≤v*v*j) (mul_self_pos.mpr nz)
    by_cases low : j<k S
    · have := (tag S hs).short
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨j.toNat,Finset.mem_range.mpr (by omega),by rw [Int.toNat_of_nonneg pos,←eq]⟩)
    have stop : r S<j+k T+1 := lt_of_not_ge (gap (tag S hs) (tag T ht) ap eq (by omega))
    have := (tag T ht).short
    have le : 0≤r S-j := by unfold j;omega
    rcases extra with val|meet
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(r S-j).toNat,Finset.mem_range.mpr (by omega),by
          rw [Int.toNat_of_nonneg le,sub_sub_cancel,←eq]⟩)
    have small : S∩T⊆{f T,f T+v*k T} := by
      intro u hu
      obtain ⟨b,_,br,bs⟩ := (tag S hs).all u (Finset.mem_inter.mp hu).1
      obtain ⟨d,dlo,_,dt⟩ := (tag T ht).all u (Finset.mem_inter.mp hu).2
      rcases dlo with rfl|dl
      · simp [dt]
      have bd : b=j+d := by
        apply mul_left_cancel₀ nz
        rw [eq] at dt
        rw [mul_add]
        omega
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by rwa [show k T=d by omega]))
    have lim := (Finset.card_le_card small).trans (Finset.card_insert_le ..)
    rw [Finset.card_singleton] at lim
    have := meet S hs T ht
    omega
  have size := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  rw [Finset.card_image_of_injOn inject] at size
  have l : I.card≤E := Finset.card_image_le.trans (Finset.card_range _).le
  have b : J.card≤e := Finset.card_image_le.trans (Finset.card_range _).le
  omega

end JSP233.GradeOrbit
