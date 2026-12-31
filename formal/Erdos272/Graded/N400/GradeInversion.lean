module

public import Erdos272.Graded.N400.GradeBracket

@[expose] public section
namespace JSP233.GradeBracket
open StarCompletion APGeometry APCount41 APClasses88404
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n D : ℕ} {x p d z : ℤ} {P I J : Finset ℤ} {F K : Finset (Finset ℤ)}
  {L H : Finset ℤ → ℤ}

structure Family (n : ℕ) (K : Finset (Finset ℤ)) (L H : Finset ℤ → ℤ) : Prop where
  box : ∀ I∈K,1≤L I ∧ H I≤n
  common : ∀ I∈K,∀ J∈K,L I≤H J
  inj : ∀ I∈K,∀ J∈K,L I=L J → H I=H J → I=J

theorem intervals (law : Legal (Ground n) F) : Family n (StepAP F 1) Low High := by
  have nonempty (I) (i : I∈StepAP F 1) := isAP_nonempty (is_ap i)
  constructor
  · intro I i
    have inside (x) (hx : x∈I) := (mem_ground n x).mp (law.1 I (subset F 1 i) hx)
    exact ⟨(inside _ (low_spec (nonempty I i)).1).1,(inside _ (high_spec (nonempty I i)).1).2⟩
  · intro I i J j
    obtain ⟨c,_,all⟩ := common_root law ⟨I,i⟩
    exact ((low_spec (nonempty I i)).2 c (all I i)).trans ((high_spec (nonempty J j)).2 c (all J j))
  intro I i J j l h
  exact (CoverWindow.segment i).trans
    ((congrArg₂ Finset.Icc l h).trans (CoverWindow.segment j).symm)

theorem Family.reflect (g : Family n K L H) : Family n K (turn n ∘ H) (turn n ∘ L) := by
  constructor
  · intro I h
    have := g.box I h
    simp only [Function.comp_apply,turn]
    omega
  · intro I i J j
    have := g.common J j I i
    simp only [Function.comp_apply,turn]
    omega
  intro I i J j u v
  simp only [Function.comp_apply,turn] at u v
  exact g.inj I i J j (by omega) (by omega)

theorem Family.product (g : Family n K L H) : K.card≤(K.image L).card*(K.image H).card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn (fun I => (L I,H I)) (fun I h => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ h,Finset.mem_image_of_mem _ h⟩)
    (fun I i J j h => g.inj I i J j (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem small (g : Family n K L H) (pos : 0<d) (ht : 1+7*d≤z)
    (fl : ∀ T∈K,z-2*d<L T ∧ L T≤z) (right : ∀ T∈K,z-d<H T)
    (ne : K.Nonempty) : 12*K.card≤n*n := by
  obtain ⟨I,i⟩ := ne
  have endpt := right I i
  have := (g.box I i).2
  have a : ((K.image L).card:ℤ)≤2*d := by
    have h := Finset.card_le_card (show K.image L⊆Finset.Icc (z-2*d+1) z by
      intro x h
      obtain ⟨T,t,rfl⟩ := Finset.mem_image.mp h
      have := fl T t
      exact Finset.mem_Icc.mpr (by omega))
    rw [Int.card_Icc] at h
    omega
  have b : ((K.image H).card:ℤ)≤n-6*d := by
    have h := Finset.card_le_card (show K.image H⊆Finset.Icc (z-d+1) (n:ℤ) by
      intro x h
      obtain ⟨T,t,rfl⟩ := Finset.mem_image.mp h
      have := right T t
      exact Finset.mem_Icc.mpr ⟨by omega,(g.box T t).2⟩)
    rw [Int.card_Icc] at h
    omega
  have mul : (K.card:ℤ)≤2*d*(n-6*d) :=
    (show (K.card:ℤ)≤(K.image L).card*((K.image H).card:ℤ) by exact_mod_cast g.product).trans
      (mul_le_mul a b (by positivity) (by positivity))
  exact_mod_cast (show 12*(K.card:ℤ)≤n*(n:ℤ) by nlinarith only [mul,sq_nonneg ((n:ℤ)-12*d)])

/-- In a family of more than n²/12 intervals, a marked left endpoint
forbids a drop of one full stride at any later left endpoint. -/
theorem ordered (g : Family n K L H) (dense : n*n<12*K.card)
    (i : I∈K) (j : J∈K) (w : Witness n D K L H (L I)) (lt : L I<L J) :
    H I<H J+D := by
  obtain ⟨d,p,P,ap,big,len,sub,no,meet,mid⟩ := w
  obtain ⟨z,hz,lo,hi⟩ := meet J j (by simp only [Finset.mem_Icc];omega)
  have pos := ap.1
  by_contra! rev
  have stop : z=P.max' ⟨_,hz⟩ := by
    have last := P.max'_mem ⟨_,hz⟩
    have le := P.le_max' z hz
    by_contra ne
    have dist := Int.le_of_dvd (by omega : 0<P.max' ⟨_,hz⟩-z) (apAt_dvd_sub ap hz last)
    have next : z+d∈P := apAt_fill ap hz last (by omega) (by omega) (by simp)
    have := mid I i le_rfl (g.common I i I i) _ hz next (by omega) (by omega)
    omega
  have mn := P.min'_mem ⟨_,hz⟩
  have span := apAt_span_eq ap ⟨_,hz⟩
  have long := mul_le_mul_of_nonneg_left (show (7:ℤ)≤(P.card:ℤ)-1 by omega) pos.le
  have room : P.min' ⟨_,hz⟩+7*d≤z := by omega
  have prev : z-d∈P := apAt_fill ap mn hz (by omega) (by omega)
    (by rw [sub_right_comm]; exact dvd_sub (apAt_dvd_sub ap mn hz) (dvd_refl _))
  have before : z-2*d∈P := apAt_fill ap mn hz (by omega) (by omega)
    (by rw [sub_right_comm]; exact dvd_sub (apAt_dvd_sub ap mn hz) (dvd_mul_left ..))
  have bound : z-d<L I := by
    by_contra! le
    have := mid I i le_rfl (g.common I i I i) _ prev (by simpa using hz) le (by omega)
    omega
  refine dense.not_ge (small g pos (z:=z) (by have := (mem_ground n _).mp (sub mn); omega)
    ?_ (fun T t => bound.trans_le (g.common I i T t)) ⟨I,i⟩)
  intro T t
  constructor
  · by_contra! far
    have e := g.common I i T t
    have := mid T t (by omega) e _ before (by rwa [show z-2*d+d=z-d by omega]) far (by omega)
    omega
  by_contra! far
  obtain ⟨v,vp,a,_⟩ := meet T t (by simp only [Finset.mem_Icc];omega)
  have := P.le_max' v vp
  omega

end JSP233.GradeBracket
