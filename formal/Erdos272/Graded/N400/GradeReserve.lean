module

public import Erdos272.Graded.N400.GradeGap
public import Erdos272.Graded.N400.GradeFar

@[expose] public section
namespace JSP233.GradeReserve
open StarCompletion StarResources30 AffineLine30 CrossLine30 LowSteps32 LongTerminal35
open StaircaseGeometry StaircaseCertificate StaircaseSupply StaircaseTailBridge29
open GradeGap (Far)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000

private def gap (p : ℕ×ℕ) : ℤ := if p.1=0 then (p.2:ℤ)-1 else -1
private def link (p : ℕ×ℕ) := ({gap p,(p.2:ℤ)} : Finset ℤ)

private def Separated (C : Finset (ℕ×ℕ)) (W : Finset (Finset ℤ)) : Prop :=
  ∀ Q∈W, ∃ x y : ℕ, Q={(x:ℤ),(y:ℤ)} ∧ 0<x ∧ x<y ∧ y≤Width C ∧
    112*(Height C+Width C)<200*(y-x)

/-- With at most one step to the left, use the last two points for
a positive window and the two extreme points for a crossing window. -/
private theorem thin {C : Finset (ℕ×ℕ)} {W : Finset (Finset ℤ)}
    (valid : ∀p∈C, Valid p) (few : Height C≤1) (far : Separated C W) :
    C.card≤(PrimitivePool (Family C) \ W).card := by
  have data (p) (hp : p∈C) : p.1≤1 ∧ 3≤p.1+p.2 ∧ p.2≤Width C :=
    ⟨(Finset.le_sup (f:=Prod.fst) hp).trans few,valid p hp,Finset.le_sup (f:=Prod.snd) hp⟩
  have rel (p) (hp : p∈C) : gap p < (p.2:ℤ) := by
    obtain ⟨a,b,_⟩ := data p hp
    unfold gap; split <;> omega
  have inj : Set.InjOn link C := by
    intro p hp q hq e
    obtain ⟨l,r,_⟩ := data p hp
    obtain ⟨a,b,_⟩ := data q hq
    obtain ⟨x,y⟩ := ordered_pair_injective (rel p hp) (rel q hq) e
    unfold gap at x
    apply Prod.ext <;> split_ifs at x <;> omega
  rw [←Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  intro Q hQ
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨l,r,t⟩ := data p hp
  apply Finset.mem_sdiff.mpr
  constructor
  · apply Finset.mem_biUnion.mpr
    refine ⟨Window p.1 p.2,Finset.mem_image.mpr ⟨p,hp,rfl⟩,(mem_primitiveBadPairs _ _).mpr ⟨?_,?_⟩⟩
    · intro x hx
      simp only [link,Finset.mem_insert,Finset.mem_singleton,gap] at hx
      rw [mem_window]
      split_ifs at hx <;> omega
    by_cases z : p.1=0
    · have ge : 3≤p.2 := by omega
      have cop : Nat.gcd (p.2-1) p.2=1 := by
        have e := Nat.gcd_add_self_right (p.2-1) 1
        rwa [show 1+(p.2-1)=p.2 by omega,Nat.gcd_one_right] at e
      simpa [link,gap,z,Nat.cast_sub (show 1≤p.2 by omega)] using
        (positive_pair_iff p.2 (p.2-1) (by omega) (by omega)).mpr ⟨cop,ge⟩
    simpa [link,gap,z] using
      (mixed_pair_iff 1 p.2 (by omega) (by omega)).mpr ⟨by simp,by omega⟩
  · intro hit
    obtain ⟨x,y,eq,px,xy,h,dist⟩ := far _ hit
    obtain ⟨a,b⟩ := ordered_pair_injective (rel p hp) (by exact_mod_cast xy) eq
    unfold gap at a
    split at a <;> omega

private theorem triangle {C : Finset (ℕ×ℕ)} {W : Finset (Finset ℤ)}
    (lo : 2≤Height C) (far : Separated C W) : W.card≤GradeFar.loss (Width C) := by
  let k := 112*(Width C+2)/200
  let b := Width C-k
  let R (i j : ℕ) := ({((j+1:ℕ):ℤ),((i+k+1:ℕ):ℤ)} : Finset ℤ)
  have sub : W⊆(Finset.range b).biUnion fun i => (Finset.range i).image (R i) := by
    intro Q h
    obtain ⟨x,y,eq,px,xy,yw,dist⟩ := far Q h
    have long : x+k<y := by unfold k; omega
    apply Finset.mem_biUnion.mpr
    refine ⟨y-k-1,Finset.mem_range.mpr (by unfold b; omega),Finset.mem_image.mpr
      ⟨x-1,Finset.mem_range.mpr (by omega),?_⟩⟩
    unfold R
    rw [show x-1+1=x by omega,show y-k-1+k+1=y by omega,eq]
  calc
    _ ≤ _ := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ i∈Finset.range b,i := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans_eq (Finset.card_range i)
    _ = _ := by rw [Finset.sum_range_id,←Nat.choose_two_right]; rfl

private theorem local_count {C : Finset (ℕ×ℕ)} {W : Finset (Finset ℤ)}
    (valid : ∀p∈C, Valid p) (hi : Width C≤698) (far : Separated C W) (ne : W.Nonempty) :
    C.card≤(PrimitivePool (Family C) \ W).card := by
  by_cases sm : Height C≤1
  · exact thin valid sm far
  obtain ⟨Q,hQ⟩ := ne
  obtain ⟨x,y,_,a,b,c,d⟩ := far _ hQ
  have full := GradeFar.rectangle valid (by omega) hi (by omega)
  have pay := triangle (by omega) far
  have left := Finset.card_le_card (Finset.inter_subset_right (s₁:=PrimitivePool (Family C)) (s₂:=W))
  have := Finset.card_sdiff_add_card_inter (PrimitivePool (Family C)) W
  omega

private theorem coordinates {N c d : ℕ} {C : Finset (ℕ×ℕ)} {W : Finset (Finset ℤ)}
    (hd : 0<d) (span : (Height C+Width C)*d≤N) (far : Far N c W) :
    Separated C ((PrimitivePool (Family C)).filter fun Q => mapSet c d Q ∈ W) := by
  intro Q hQ
  obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hQ
  obtain ⟨S,hS,h⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨u,v,e,cu,_,len⟩ := far _ hit
  obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp (show u∈mapSet c d Q by rw [e]; simp)
  obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp (show v∈mapSet c d Q by rw [e]; simp)
  have dz : (0:ℤ)<d := by omega
  have wy := (mem_window _ _ _).mp (((mem_primitiveBadPairs _ _).mp h).1 hy)
  have r : p.2≤Width C := Finset.le_sup (f:=Prod.snd) hp
  have eq : Q={x,y} := by
    apply mapSet_injective c d dz
    rw [e]
    simp [mapSet,ex,ey]
  unfold affine at ex ey
  have a : 0<x := by apply lt_of_mul_lt_mul_left _ dz.le; rw [mul_zero]; omega
  have b : x<y := by apply lt_of_mul_lt_mul_left _ dz.le; omega
  refine ⟨x.toNat,y.toNat,by simpa only [Int.toNat_of_nonneg a.le,Int.toNat_of_nonneg (a.trans b).le] using eq,by omega,by omega,by omega,?_⟩
  have top : ((Height C:ℤ)+Width C)*d≤N := by exact_mod_cast span
  have long : 112*((Height C:ℤ)+Width C)<200*(y-x) := by
    apply lt_of_mul_lt_mul_right _ dz.le
    linarith only [top,len,ex,ey]
  omega

theorem pool {N c : ℕ} {F W : Finset (Finset ℤ)}
    (hi : N≤698) (hc : (c:ℤ)∈Ground N) (ground : ∀ S∈F, S⊆Ground N)
    (ap : ∀ S∈F, IsAP S) (root : Rooted F c) (large : ∀ S∈F, 4≤S.card)
    (far : Far N c W) :
    F.card ≤ (APResourcePool c F \ W).card + (c-1)/2 := by
  let D := StepLabels F (trueStep c)
  let P (d) := gcdStepPool c d (StepClass F (trueStep c) d)
  have pos := actual_step_labels_positive c F ap root
  have step (d : ℤ) (mem : d∈D) : (StepClass F (trueStep c) d).card ≤
      (P d \ W).card + if d∈ActiveSteps c F (trueStep c) then 1 else 0 := by
    have dz := pos d mem
    lift d to ℕ using dz.le
    have hd : 0<d := by omega
    by_cases dis : Disjoint (P d) W
    · rw [Finset.sdiff_eq_self_of_disjoint dis]
      exact actual_step_class_count c F ap root large d mem
    obtain ⟨C,eq,valid,bounds⟩ := actual_class_coordinates N c F ground ap root large hc d hd
    have a : Height C*d≤leftCapacity c := (Nat.le_div_iff_mul_le hd).mp
      (Finset.sup_le fun p hp => (Nat.le_div_iff_mul_le hd).mpr (bounds p hp).1)
    have b : Width C*d≤rightCapacity N c := (Nat.le_div_iff_mul_le hd).mp
      (Finset.sup_le fun p hp => (Nat.le_div_iff_mul_le hd).mpr (bounds p hp).2)
    unfold leftCapacity at a
    unfold rightCapacity at b
    have := (mem_ground _ _).mp hc
    have span : (Height C+Width C)*d≤N := by rw [Nat.add_mul]; omega
    have up : Width C≤698 := (Nat.le_mul_of_pos_right _ hd).trans (by omega)
    let U := PrimitivePool (Family C)
    let X := U.filter fun Q => mapSet c d Q∈W
    have poolEq : P d=U.image (mapSet c d) := by
      unfold P
      rw [←eq,gcdStepPool_mapFamily _ _ dz]
    have ne : X.Nonempty := by
      obtain ⟨Q,hQ,w⟩ := Finset.not_disjoint_iff.mp dis
      rw [poolEq] at hQ
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hQ
      exact ⟨q,Finset.mem_filter.mpr ⟨hq,w⟩⟩
    have inc : (U \ X).image (mapSet c d) ⊆ P d \ W := by
      intro q hq
      obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨inU,out⟩ := Finset.mem_sdiff.mp hQ
      rw [poolEq]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ inU,
        fun w => out (Finset.mem_filter.mpr ⟨inU,w⟩)⟩
    have le := Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ (mapSet_injective c d dz)] at le
    rw [←eq,mapFamily_card _ _ dz,family_card]
    exact le_add_right ((local_count valid up (coordinates hd span far) ne).trans le)
  have all : (∑ d∈D, (P d \ W).card) ≤ (APResourcePool c F \ W).card := by
    rw [←Finset.card_biUnion (s:=D) (t:=fun d => P d \ W) (by
      intro d hd e he ne
      exact (step_pools_disjoint c d e _ _ (pos d hd) (pos e he) ne).mono
        Finset.sdiff_subset Finset.sdiff_subset)]
    apply Finset.card_le_card
    intro Q hQ
    obtain ⟨d,hd,h⟩ := Finset.mem_biUnion.mp hQ
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨d,hd,(Finset.mem_sdiff.mp h).1⟩,
      (Finset.mem_sdiff.mp h).2⟩
  have bound : APActiveSteps c F ⊆ Finset.Icc 1 (((c-1)/2:ℕ):ℤ) := by
    intro d hd
    obtain ⟨a,b,_⟩ := active_step_geometry c _ F ap root ground hd
    have := (mem_ground _ _).mp b
    exact Finset.mem_Icc.mpr (by omega)
  have cap := Finset.card_le_card bound
  rw [Int.card_Icc] at cap
  have sum := Finset.sum_le_sum step
  unfold D at sum
  rw [sum_stepClass_card,Finset.sum_add_distrib,sum_active_indicator] at sum
  exact sum.trans (Nat.add_le_add all (show (APActiveSteps c F).card≤(c-1)/2 by omega))

end JSP233.GradeReserve
