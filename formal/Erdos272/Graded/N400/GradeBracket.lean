module

public import Erdos272.Graded.N400.GradeSingle

@[expose] public section
namespace JSP233.GradeBracket
open StarCompletion APGeometry APCount41 APClasses88404 SourceBridge208 FarCapacity112
open CoverWindow (segment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {n D : ℕ} {x p d z : ℤ} {S P I : Finset ℤ} {F K : Finset (Finset ℤ)}
  {L H : Finset ℤ → ℤ}

/-- When an interval contains the only outside point and two consecutive
core points, the outside point lies strictly between those two. -/
theorem between (law : Legal (Ground n) F) (hs : S∈F) (hi : I∈F) (ai : IsAP I)
    (core : MaximumAPCore S P) (ap : APAt d p P) (one : (S\P).card≤1)
    (mark : x∈S\P) (hit : x∈I) (left : z∈P∩I) (right : z+d∈P∩I) :
    z<x ∧ x<z+d := by
  obtain ⟨m,no⟩ := Finset.mem_sdiff.mp mark
  have maxP := (maximum_core_is_maximal core).2.2
  have ne : S≠I := by
    rintro rfl
    have := maxP S core.1 (Finset.Subset.refl _) ai
    exact no (this ▸ m)
  obtain ⟨zp,zi⟩ := Finset.mem_inter.mp left
  obtain ⟨wp,wi⟩ := Finset.mem_inter.mp right
  have a := Finset.mem_inter.mpr ⟨core.1 zp,zi⟩
  have b := Finset.mem_inter.mpr ⟨core.1 wp,wi⟩
  obtain ⟨e,q,step,_⟩ := (isAP_iff_exists_APAt _).mp (law.2 S hs I hi ne)
  have dv : e∣d := by simpa using apAt_dvd_sub step a b
  have strict : e<d := by
    refine lt_of_le_of_ne (Int.le_of_dvd ap.1 dv) ?_
    intro eq
    subst d
    have un : IsAP (P∪(S∩I)) := by
      apply (isAP_iff_exists_APAt _).mpr
      refine ⟨e,z,?_,Finset.mem_union_left _ zp⟩
      change PrivateUnion.APAt e z (fun u => u∈P∪(S∩I))
      simpa only [Finset.mem_union] using PrivateUnion.union_APAt e z
        (fun u => u∈P) (fun u => u∈S∩I) (apAt_rebase ap zp) (apAt_rebase step a) zp a
    have eq := maxP _ Finset.subset_union_left (Finset.union_subset core.1 Finset.inter_subset_left) un
    exact no (eq ▸ Finset.mem_union_right P (Finset.mem_inter.mpr ⟨m,hit⟩))
  have pos := step.1
  have h : z+e∈S∩I := apAt_fill step a b (by omega) (by omega) (by simp)
  have off : z+e∉P := by
    intro u
    have : d∣e := by simpa using apAt_dvd_sub ap zp u
    exact strict.not_ge (Int.le_of_dvd pos this)
  have := Finset.card_le_one.mp one _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp h).1,off⟩) _ mark
  omega

def Witness (n D : ℕ) (K : Finset (Finset ℤ)) (L H : Finset ℤ → ℤ) (x : ℤ) :=
  ∃ (d p : ℤ) (P : Finset ℤ), APAt d p P ∧ d≤D ∧ 8≤P.card ∧ P⊆Ground n ∧ x∉P ∧
    (∀ I∈K,x∉Finset.Icc (L I) (H I) → ∃ z∈P,L I≤z ∧ z≤H I) ∧
    (∀ I∈K,L I≤x → x≤H I → ∀ z∈P,z+d∈P → L I≤z → z+d≤H I → z<x ∧ x<z+d)

theorem witness (law : Legal (Ground n) F) (hs : S∈F) (core : MaximumAPCore S P)
    (ap : APAt d p P) (limit : d≤D) (large : 8≤P.card)
    (one : (S\P).card≤1) (mark : x∈S\P) :
    Witness n D (StepAP F 1) Low High x := by
  refine ⟨d,p,P,ap,limit,large,core.1.trans (law.1 S hs),(Finset.mem_sdiff.mp mark).2,?_,?_⟩
  · intro I hi no
    rw [← segment hi] at no
    have ne : S≠I := by rintro rfl; exact no (Finset.mem_sdiff.mp mark).1
    obtain ⟨z,h⟩ := isAP_nonempty (law.2 S hs I (subset F 1 hi) ne)
    obtain ⟨a,b⟩ := Finset.mem_inter.mp h
    have mem : z∈P := by
      by_contra out
      have := Finset.card_le_one.mp one _ (Finset.mem_sdiff.mpr ⟨a,out⟩) _ mark
      exact no (this ▸ b)
    exact ⟨z,mem,Finset.mem_Icc.mp (segment hi ▸ b)⟩
  intro I hi l h z zp wp a b
  have := ap.1
  apply between (z:=z) law hs (subset F 1 hi) (is_ap hi) core ap one mark
  · rw [segment hi]; exact Finset.mem_Icc.mpr ⟨l,h⟩
  · exact Finset.mem_inter.mpr ⟨zp,by rw [segment hi]; exact Finset.mem_Icc.mpr ⟨a,by omega⟩⟩
  exact Finset.mem_inter.mpr ⟨wp,by rw [segment hi]; exact Finset.mem_Icc.mpr ⟨by omega,b⟩⟩

def turn (n : ℕ) (x : ℤ) := (n:ℤ)+1-x

theorem reflect (w : Witness n D K L H x) :
    Witness n D K (turn n ∘ H) (turn n ∘ L) (turn n x) := by
  obtain ⟨d,p,P,ap,top,len,sub,out,hit,gap⟩ := w
  let R := P.image (turn n)
  have mem (z) : z∈R ↔ turn n z∈P := by
    unfold R turn
    rw [Finset.mem_image]
    exact ⟨fun ⟨u,h,e⟩ => by rwa [show (n:ℤ)+1-z=u by omega],
      fun h => ⟨_,h,by omega⟩⟩
  have inj : Function.Injective (turn n) := by intro i j h; unfold turn at h; omega
  refine ⟨d,turn n p,R,?_,top,?_,?_,?_,?_,?_⟩
  · obtain ⟨pos,l,r,f⟩ := ap
    refine ⟨pos,turn n r,turn n l,fun z => ?_⟩
    change z∈R ↔ _
    change ∀ u,u∈P ↔ l≤u ∧ u≤r ∧ d∣u-p at f
    rw [mem,f,show z-turn n p= -(turn n z-p) by unfold turn;ring,dvd_neg]
    unfold turn
    omega
  · rwa [show R=P.image (turn n) from rfl,Finset.card_image_of_injective _ inj]
  · intro z hz
    have h := (mem_ground n _).mp (sub ((mem z).mp hz))
    unfold turn at h
    exact (mem_ground n z).mpr (by omega)
  · rw [mem,show turn n (turn n x)=x by unfold turn;omega]
    exact out
  · intro I hi no
    simp only [Function.comp_apply,Finset.mem_Icc,turn] at no
    obtain ⟨z,zp,l,h⟩ := hit I hi (by rw [Finset.mem_Icc];omega)
    exact ⟨_,Finset.mem_image_of_mem (turn n) zp,by simp only [Function.comp_apply,turn]; omega⟩
  intro I hi l h z m u a b
  have pos := ap.1
  rw [mem] at m u
  simp only [Function.comp_apply,turn] at l h a b m u ⊢
  have e := gap I hi (by omega) (by omega) _ u (by rwa [show (n:ℤ)+1-(z+d)+d=n+1-z by omega])
    (by omega) (by omega)
  omega

end JSP233.GradeBracket
