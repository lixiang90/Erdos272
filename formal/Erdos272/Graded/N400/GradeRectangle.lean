module

public import Erdos272.Counting.N850.ChainBudget
import all Erdos272.Counting.N850.ChainBudget

@[expose] public section
namespace JSP233.GradeRectangle
open StarCompletion StarResources30 CrossLine30 AffineLine30 LowSteps32
open StaircaseGeometry StaircaseCertificate StaircaseSupply StaircaseTailBridge29
open TotientRows208 FrontierDensity208 LocalizedMiddle208 CoprimeDensity52 ResourceSymmetry56
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2500000

/-- A single one-dimensional check handles both sides of every rectangle. -/
private theorem axis {k : ℕ} (lo : 2≤k) (hi : k≤698) :
    116*((k:ℝ)^2+2*k)+200≤400*TotientTriangle k+2100 := by
  by_cases small : k≤60
  · have tab : ∀ i∈Finset.Icc 2 60, 116*(i^2+2*i)+200≤400*TotientTriangle i+2100 := by
      decide +kernel
    exact_mod_cast tab k (Finset.mem_Icc.mpr ⟨lo,small⟩)
  have a := (CovarianceWindow213.finite_frontiers (by omega : k≤720896)).2.2 k le_rfl
  unfold Rho at a
  have n : (60:ℝ)≤k := by exact_mod_cast (show 60≤k by omega)
  linarith only [a,n,sq_nonneg ((k:ℝ)-60)]

private theorem swap (h w : ℕ) :
    (coprimeRectangle h w).card=(coprimeRectangle w h).card := by
  have eq : (coprimeRectangle h w).image Prod.swap=coprimeRectangle w h := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨a,b,c,d,e⟩ := mem_rectangle.mp hq
      exact mem_rectangle.mpr ⟨c,d,a,b,e.symm⟩
    intro hp
    obtain ⟨a,b,c,d,e⟩ := mem_rectangle.mp hp
    exact Finset.mem_image.mpr ⟨p.swap,mem_rectangle.mpr ⟨c,d,a,b,e.symm⟩,Prod.swap_swap p⟩
  rw [←eq, Finset.card_image_of_injective _ Prod.swap_injective]

/-- Subtract the smaller square twice. Only the square between
the two side lengths is missing. Its full diagonal is non-coprime. -/
private theorem box {h w : ℕ} (l : 2≤h) (r : 2≤w) :
    2*(TotientTriangle h:ℝ)+2*TotientTriangle w+2+((w-h:ℕ):ℝ) ≤
      2*(coprimeRectangle w h).card+((h:ℝ)-w)^2 := by
  have calc_box {a b : ℕ} (base : 2≤a) (le : a≤b) :
      ((coprimeRectangle a a).card:ℝ)+(coprimeRectangle b b).card+((b-a:ℕ):ℝ) ≤
        2*(coprimeRectangle b a).card+((a:ℝ)-b)^2 := by
    have ident := coprimeBox_card_identity le le
    rw [swap a b] at ident
    let I := Finset.Ioc a b
    let non := (I ×ˢ I).filter (fun p => ¬p.1.Coprime p.2)
    have diag : I.image (fun i => (i,i)) ⊆ non := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      have := Finset.mem_Ioc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hi⟩,
        fun g => by have := g.gcd_eq_one; simp only [Nat.gcd_self] at this; omega⟩
    have d := Finset.card_le_card diag
    rw [Finset.card_image_of_injective _ (by intro i j e; exact congrArg Prod.fst e)] at d
    have cap : (coprimeBox a b a b).card+non.card=(I ×ˢ I).card :=
      Finset.card_filter_add_card_filter_not _
    rw [Finset.card_product] at cap
    rw [show I.card=b-a from Nat.card_Ioc _ _] at cap d
    have hh : (coprimeRectangle a a).card+(coprimeRectangle b b).card+(b-a) ≤
        2*(coprimeRectangle b a).card+(b-a)*(b-a) := by omega
    have real := Nat.cast_le (α:=ℝ) |>.mpr hh
    push_cast at real
    rw [Nat.cast_sub le] at real ⊢
    linarith only [real]
  have square {k : ℕ} (hk : 2≤k) :
      2*TotientTriangle k+1=(coprimeRectangle k k).card := by
    have s := actual_square_symmetry k
    rw [ite_eq_left (by omega : 0<k),actual_triangle_totient] at s
    exact s
  have sa := congrArg (Nat.cast : ℕ→ℝ) (square l)
  have sb := congrArg (Nat.cast : ℕ→ℝ) (square r)
  push_cast at sa sb
  rcases le_total h w with ok|ok
  · linarith only [sa,sb,calc_box l ok]
  rw [swap w h,Nat.sub_eq_zero_of_le ok,Nat.cast_zero]
  linarith only [sa,sb,calc_box r ok,Nat.cast_nonneg (α:=ℝ) (h-w)]

private theorem mixed (C : Finset (ℕ×ℕ)) (r : 2≤Width C) :
    ((coprimeRectangle (Width C) (Height C)).card:ℝ) +
      (∑ i∈Finset.Icc 1 (Width C), ((Profile C i-1:ℕ):ℝ)) ≤
    (∑ i∈Finset.Icc 1 (Width C), (MixedSupply (Profile C i-1) i:ℝ)) +
      (Height C:ℝ)*Width C+1 := by
  let w := Width C
  let h := Height C
  have each (i) (hi : i∈Finset.Icc 1 w) :
      ((Row i h).card:ℝ)+((Profile C i-1:ℕ):ℝ) ≤
      (MixedSupply (Profile C i-1) i:ℝ)+h+(if 1=i then 1 else 0) := by
    let b := Profile C i-1
    have le : b≤h := actual_height_le C i
    have sub : Row i h ⊆ ((Finset.range (b+1)).filter
        (fun j => 0<j ∧ Nat.gcd j i=1 ∧ j≠i)) ∪ Finset.Ioc b h ∪
        (if 1=i then {1} else ∅) := by
      intro j hj
      obtain ⟨m,hc⟩ := Finset.mem_filter.mp hj
      have hj := Finset.mem_Icc.mp m
      have cop := hc.symm.gcd_eq_one
      by_cases diag : j=i
      · subst j
        rw [Nat.gcd_self] at cop
        subst i
        simp
      apply Finset.mem_union_left
      by_cases len : j≤b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),by omega,cop,diag⟩)
      exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr (by omega))
    have cnt := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    have out : (if 1=i then ({1}:Finset ℕ) else ∅).card=(if 1=i then 1 else 0) := by
      split <;> simp
    rw [out] at cnt
    have more := cnt.trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
    rw [Nat.card_Ioc] at more
    change (Row i h).card≤MixedSupply b i+(h-b)+_ at more
    by_cases eq : 1=i
    · rw [ite_eq_left eq] at more ⊢
      exact_mod_cast (show (Row i h).card+b≤MixedSupply b i+h+1 by omega)
    rw [ite_eq_right eq] at more ⊢
    exact_mod_cast (show (Row i h).card+b≤MixedSupply b i+h+0 by omega)
  rw [actual_rectangle_rows]
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq,ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl,by unfold w; omega⟩),
    Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm _ (h:ℝ)] at sum
  exact sum

theorem coordinates {C : Finset (ℕ×ℕ)} (valid : ∀p∈C,Valid p)
    (hl : 2≤Height C) (hr : 2≤Width C) (l : Height C≤698) (r : Width C≤698) :
    116*((Family C).card:ℝ) ≤ 100*(PrimitivePool (Family C)).card+2100 := by
  have side {k : ℕ} (two : 2≤k) :
      (∑ i∈Finset.Icc 1 k, (Nat.totient i:ℝ))=1+(TotientTriangle k:ℝ) := by
    have start : Finset.Icc 1 k=insert 1 (Finset.Icc 2 k) := by
      ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    rw [start,Finset.sum_insert (by simp),Nat.totient_one,Nat.cast_one,←Nat.cast_sum]
    rfl
  have p := actual_pool_eq_totient C hl hr
  rw [side hl,side hr] at p
  have d : ((Family C).card:ℝ)≤(Family (ValidDown C)).card := by
    exact_mod_cast validDown_demand_mono valid
  linarith only [d.trans (actual_demand_le C),actual_height_sum_le_rectangle C,p,
    mixed C hr,box hl hr,Nat.cast_nonneg (α:=ℝ) (Width C-Height C),axis hl l,axis hr r,sq_nonneg ((Height C:ℝ)-Width C)]

/-- Apply the square inequality on the actual coordinates of an active step. -/
private theorem step {N d : ℕ} {c : ℤ} {F : Finset (Finset ℤ)} (hi : N≤698)
    (hc : c∈Ground N) (hd : 0<d) (ground : ∀ S∈F, S⊆Ground N)
    (ap : ∀ S∈F, IsAP S) (root : Rooted F c) (large : ∀ S∈F, 4≤S.card)
    (active : (d:ℤ)∈APActiveSteps c F) :
    let U := StepClass F (trueStep c) (d:ℤ)
    116*(U.card:ℝ)≤100*(gcdStepPool c (d:ℤ) U).card+2100 := by
  have dz : (0:ℤ)<d := by exact_mod_cast hd
  obtain ⟨C,eq,valid,bounds⟩ := actual_class_coordinates N c F ground ap root large hc d hd
  have arm (x : ℤ) (hit : ∃ S∈StepClass F (trueStep c) (d:ℤ), affine c d x∈S) :
      ∃ p∈C, x∈Window p.1 p.2 := by
    rw [←eq] at hit
    obtain ⟨S,hS,hx⟩ := hit
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hT
    exact ⟨p,hp,(mem_mapSet _ _ dz _ _).mp hx⟩
  obtain ⟨_,left,right⟩ := Finset.mem_filter.mp active
  obtain ⟨u,hu,xu⟩ := arm (-2) (by simpa [affine,sub_eq_add_neg,mul_comm] using left)
  obtain ⟨v,hv,yv⟩ := arm 2 (by simpa [affine,mul_comm] using right)
  have a := (mem_window _ _ _).mp xu
  have b := (mem_window _ _ _).mp yv
  have p : u.1≤Height C := Finset.le_sup (f:=Prod.fst) hu
  have q : v.2≤Width C := Finset.le_sup (f:=Prod.snd) hv
  have x : Height C≤leftCapacity c := Finset.sup_le (fun p hp =>
    ((Nat.le_div_iff_mul_le hd).mpr (bounds p hp).1).trans (Nat.div_le_self _ _))
  have y : Width C≤rightCapacity N c := Finset.sup_le (fun p hp =>
    ((Nat.le_div_iff_mul_le hd).mpr (bounds p hp).2).trans (Nat.div_le_self _ _))
  unfold leftCapacity at x
  unfold rightCapacity at y
  have := (mem_ground N c).mp hc
  dsimp only
  rw [←eq,mapFamily_card _ _ dz,gcdStepPool_mapFamily_card _ _ dz]
  exact coordinates valid (by omega) (by omega) (by omega) (by omega)

theorem budget {N : ℕ} {c : ℤ} {F : Finset (Finset ℤ)} (hi : N≤698)
    (hc : c∈Ground N) (law : Legal (Ground N) F) :
    let A := APLarge (RootPart F c)
    let L := StarMidpoint67702.LowActive 16 c A
    (F.card:ℝ)+16/100*(∑ d∈L,((StepClass A (trueStep c) (d:ℤ)).card:ℝ)) ≤
      (Avoiders F c).card+(CommonKernel (Ground N) F c).card+
      ((N-1).choose 2:ℕ)+((N-1:ℕ):ℝ)/4+16*21 := by
  let A := APLarge (RootPart F c)
  let L := StarMidpoint67702.LowActive 16 c A
  let D := L.image (fun d : ℕ => (d:ℤ))
  let size (d : ℤ) : ℝ := (StepClass A (trueStep c) d).card
  let credit (d : ℤ) := 16/100*size d-21
  have ground : ∀ S∈A, S⊆Ground N := fun S hs =>
    law.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have ap : ∀ S∈A, IsAP S := fun _ hs => (Finset.mem_filter.mp hs).2.1
  have root : Rooted A c := fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have large : ∀ S∈A, 4≤S.card := fun _ hs => (Finset.mem_filter.mp hs).2.2
  have active (d : ℕ) (hd : d∈L) : (d:ℤ)∈APActiveSteps c A := (Finset.mem_filter.mp hd).2.1
  have sub : L⊆Finset.Icc 1 16 := by
    intro d hd
    have mem := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp
      (nat_labels_bound N c A ground ap root large mem.1)).1,mem.2.2⟩
  have paid := ChainBudget.sum_credits hc law D credit (by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    exact active i hi) (by
    intro d hd
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hd
    have p := step hi hc (Finset.mem_Icc.mp (sub mem)).1 ground ap root large (active i mem)
    dsimp only [credit,size]
    linarith only [p])
  unfold D at paid
  rw [Finset.sum_image (fun i _ j _ h => Int.ofNat_inj.mp h)] at paid
  simp only [credit,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at paid
  have cap : (L.card:ℝ)≤16 := by exact_mod_cast (Finset.card_le_card sub).trans (by decide : (Finset.Icc 1 16).card≤16)
  change (F.card:ℝ)+16/100*(∑ d∈L,size (d:ℤ))≤_
  linarith only [paid,cap]

end JSP233.GradeRectangle
