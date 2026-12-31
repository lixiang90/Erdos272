module

public import Erdos272.Graded.N400.GradeSolo
public import Erdos272.Counting.N775.OffsetTotal
public import Erdos272.Counting.N1120.JointPool
public import Erdos272.Resources.N150465.DensePool150465

@[expose] public section
namespace JSP233.GradeRare
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112 IntrinsicTriples208
open PureSource208 CoreUnionSource200000 MixedCore200000 PairPool200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def radius (s : ℕ) := (s-2)/7

variable {x p : ℤ} {d s : ℕ} {P S : Finset ℤ}

/-- Number the core from the end facing the mark. -/
private theorem oriented (ap : APAt (d:ℤ) p P) (ne : P.Nonempty) (out : x∉P)
    (phase : ∀ y∈P,(d:ℤ)∣y-x) :
    ∃ r : ℤ, (r=1 ∨ r= -1) ∧ ∃ a : ℤ,0<a ∧
      ∀ y, y∈P ↔ ∃ i : ℕ,i<P.card ∧ r*(y-x)=a+d*i := by
  let A := P.min' ne
  let B := P.max' ne
  have pos := ap.1
  have grid (y) : y∈P ↔ ∃ i : ℕ,i<P.card ∧ y=A+d*(i:ℤ) := by
    conv => lhs; rw [apAt_eq_range ap ne]
    simp only [Finset.mem_image,Finset.mem_range,A,eq_comm]
  by_cases h : x<A
  · refine ⟨1,.inl rfl,A-x,by omega,fun y => ?_⟩
    rw [grid]
    exact exists_congr fun i => and_congr_right fun _ => by simp only [one_mul]; omega
  have ab : B-A=(d:ℤ)*(P.card-1:ℤ) := apAt_span_eq ap ne
  have large : B<x := by
    by_contra! e
    apply out
    exact apAt_fill ap (P.min'_mem ne) (P.max'_mem ne) (by omega) e
      (by simpa using dvd_neg.mpr (phase _ (P.min'_mem ne)))
  refine ⟨-1,.inr rfl,x-B,by omega,fun y => ?_⟩
  rw [grid]
  have rev (i : ℕ) (hi : i<P.card) :
      (d:ℤ)*(P.card-1-i:ℕ)=B-A-(d:ℤ)*i := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega : 1≤P.card),Nat.cast_one,
      mul_sub,←ab]
  constructor <;> rintro ⟨i,hi,k⟩ <;>
    exact ⟨P.card-1-i,by omega,by rw [rev _ hi]; simp only [neg_one_mul] at *; omega⟩

/-- A progression through x and two different points on the same side
must contain its first step in that direction. -/
private theorem first_step {r u v : ℤ} {T : Finset ℤ}
    (sign : r=1 ∨ r= -1) (ap : IsAP T) (hx : x∈T) (hu : u∈T) (hv : v∈T)
    (pu : 0<r*(u-x)) (pv : 0<r*(v-x)) :
    ∃ e : ℤ, 0<e ∧ x+r*e∈T ∧ e∣r*(u-x) ∧ e∣r*(v-x) := by
  obtain ⟨e,q,frame,_⟩ := (isAP_iff_exists_APAt T).mp ap
  have pos := frame.1
  have du := apAt_dvd_sub frame hx hu
  refine ⟨e,pos,?_,dvd_mul_of_dvd_right du _,dvd_mul_of_dvd_right (apAt_dvd_sub frame hx hv) _⟩
  rcases sign with rfl|rfl
  · rw [one_mul] at pu ⊢
    have := Int.le_of_dvd pu du
    exact apAt_fill frame hx hu (by omega) (by omega) (by simp)
  rw [neg_one_mul] at pu ⊢
  have := Int.le_of_dvd pu (dvd_neg.mpr du)
  exact apAt_fill frame hu hx (by omega) (by omega) (by
    rw [show x+ -e-u= -(u-x)-e by ring]
    exact dvd_sub (dvd_neg.mpr du) (dvd_refl _))

private def ways (s j : ℕ) := (8-j)*(s-2)/(7*j)+1

private theorem total (s : ℕ) (big : 36≤s) :
    2*(∑ j∈Finset.Icc 2 7,ways s j*(j-1))+15≤5*s := by
  rw [show Finset.Icc 2 7=({2,3,4,5,6,7}:Finset ℕ) by decide]
  simp [ways]
  by_cases h : s<54
  · interval_cases s <;> decide
  omega

/-- Index a covered pair by its larger multiple j of the first step.
At gap greater than (s-2)/7, the first step can start at only
1+floor((8-j)(s-2)/(7j)) of the core sites. -/
private theorem index {i : ℕ} {e a j : ℤ} (pos : 0<(d:ℤ)) (ha : 0<a)
    (far : (d:ℤ)*((s:ℤ)-2)<7*a) (ex : e=a+d*(i:ℤ))
    (two : 2≤j) (endpt : e*j≤a+d*((s:ℤ)-2)) :
    j.toNat∈Finset.Icc 2 7 ∧ i<ways s j.toNat := by
  have ae : a≤e := by rw [ex]; exact le_add_of_nonneg_right (by positivity)
  have jl : j≤7 := by
    by_contra! h
    linarith only [endpt,far,mul_le_mul_of_nonneg_left (show 8≤j by omega) (ha.le.trans ae),ae]
  have b : 7*j*i≤(8-j)*((s:ℤ)-2) := by
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [ex] at endpt
    linarith only [endpt,mul_le_mul_of_nonneg_left far.le (show 0≤j-1 by omega)]
  refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  unfold ways
  apply Nat.lt_succ_of_le
  rw [Nat.le_div_iff_mul_le (by omega : 0<7*j.toNat),Nat.mul_comm i]
  have sj : 2≤s := by
    by_contra! h
    have := mul_neg_of_pos_of_neg pos (show (s:ℤ)-2<0 by omega)
    linarith only [this,endpt,ae,ha,mul_le_mul_of_nonneg_left two (ha.le.trans ae)]
  zify [sj,show j.toNat≤8 by omega]
  simpa only [Int.toNat_of_nonneg (by omega : 0≤j)] using b

/-- An off-core mark with a low triple cost lies within one seventh
of the first s-2 core steps. -/
theorem near (ap : APAt (d:ℤ) p P) (inc : P⊆S) (len : s-1≤P.card) (big : 36≤s)
    (one : (S\P).card=1) (hx : x∈S\P) (low : 2*(Pool S).card<(s-4)^2)
    (phase : ∀ y∈P,(d:ℤ)∣y-x) :
    ∃ y∈P, y-x≤d*(radius s:ℤ) ∧ x-y≤d*(radius s:ℤ) := by
  obtain ⟨xs,out⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨r,sign,a,ha,grid⟩ := oriented ap (Finset.card_pos.mp (by omega)) out phase
  have pos := ap.1
  let f (i : ℕ) := x+r*(a+d*(i:ℤ))
  have dist (i : ℕ) : r*(f i-x)=a+d*i := by
    unfold f; rcases sign with rfl|rfl <;> ring
  by_cases close : a≤d*(radius s:ℤ)
  · exact ⟨f 0,(grid _).mpr ⟨0,by omega,dist 0⟩,by
      rcases sign with rfl|rfl <;> simp [f] <;> omega⟩
  have far : (d:ℤ)*((s:ℤ)-2)<7*a := by
    have up : (s:ℤ)-2<7*((radius s:ℤ)+1) := by unfold radius; omega
    have gridGap := phase (f 0) ((grid _).mpr ⟨0,by omega,dist 0⟩)
    have div : (d:ℤ)∣a := by
      have h := dvd_mul_of_dvd_right gridGap r
      rw [dist] at h
      simpa using h
    have strict := Int.le_of_dvd (by omega : 0<a-d*(radius s:ℤ)) (dvd_sub div (dvd_mul_right ..))
    nlinarith only [mul_lt_mul_of_pos_left up pos,strict]
  let U := (Finset.range (s-1)).image f
  have sub : U⊆P := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact (grid _).mpr ⟨i,(Finset.mem_range.mp hi).trans_le len,dist i⟩
  have size : U.card=s-1 := by
    have inj : Function.Injective f := by
      intro i j eq
      have := dist i
      rw [eq,dist] at this
      exact_mod_cast (mul_left_cancel₀ pos.ne' (add_left_cancel this) : (j:ℤ)=i).symm
    rw [Finset.card_image_of_injective _ inj,Finset.card_range]
  let point (i : ℕ) (j : ℕ) := x+r*((a+d*(i:ℤ))*(j:ℤ))
  let pairs (j i : ℕ) := (Finset.Ico 1 j).image (fun k => ({point i k,point i j}:Finset ℤ))
  let blocks (j : ℕ) := (Finset.range (ways s j)).biUnion (pairs j)
  have paid : 2*((Finset.Icc 2 7).biUnion blocks).card+15≤5*s := by
    refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))) 15) (total s big)
    intro j _
    unfold blocks
    refine Finset.card_biUnion_le.trans ?_
    simpa only [Finset.sum_const,smul_eq_mul,Finset.card_range] using
      Finset.sum_le_sum (s:=Finset.range (ways s j)) (fun i _ =>
        show (pairs j i).card≤j-1 from Finset.card_image_le.trans_eq (Nat.card_Ico ..))
  have bounds {y} (h : y∈U) : 0<r*(y-x) ∧ r*(y-x)≤a+d*((s:ℤ)-2) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    rw [dist]
    have := Finset.mem_range.mp hi
    exact ⟨by positivity,add_le_add le_rfl (mul_le_mul_of_nonneg_left (by omega) pos.le)⟩
  have cover : U.powersetCard 2 ⊆ GoodPairs S U x ∪ (Finset.Icc 2 7).biUnion blocks := by
    intro Q hQ
    obtain ⟨inU,two⟩ := Finset.mem_powersetCard.mp hQ
    refine Finset.mem_union.mpr (or_iff_not_imp_left.mpr ?_)
    intro miss
    have occurs : ∃ T,IsAP T ∧ insert x Q⊆T ∧ T⊆S := by
      by_contra impossible
      apply miss
      refine Finset.mem_filter.mpr ⟨hQ,mem_pool.mpr ⟨Finset.insert_subset_iff.mpr
        ⟨xs,inU.trans (sub.trans inc)⟩,?_,impossible⟩⟩
      rw [Finset.card_insert_of_notMem (fun h => out (sub (inU h))),two]
    obtain ⟨T,ht,inside,ts⟩ := occurs
    obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp two
    have qu : u∈Q := by simp [eq]
    have qv : v∈Q := by simp [eq]
    obtain ⟨pu,bu⟩ := bounds (inU qu)
    obtain ⟨pv,bv⟩ := bounds (inU qv)
    obtain ⟨e,he,first,du,dv⟩ := first_step sign ht (inside (Finset.mem_insert_self ..))
      (inside (Finset.mem_insert_of_mem qu)) (inside (Finset.mem_insert_of_mem qv)) pu pv
    have inP : x+r*e∈P := by
      by_contra no
      have eqn := Finset.card_le_one.mp one.le _ (Finset.mem_sdiff.mpr ⟨ts first,no⟩) _ hx
      rcases sign with rfl|rfl <;> simp at eqn <;> omega
    obtain ⟨i,_,hi⟩ := (grid _).mp inP
    have ex : e=a+d*(i:ℤ) := by
      rw [←hi]; rcases sign with rfl|rfl <;> ring
    have code {z : ℤ} (posz : 0<r*(z-x)) (div : e∣r*(z-x)) :
        ∃ j : ℤ,0<j ∧ r*(z-x)=e*j ∧ point i j.toNat=z := by
      obtain ⟨j,de⟩ := div
      have jp := pos_of_mul_pos_right (de ▸ posz : 0<e*j) he.le
      refine ⟨j,jp,de,?_⟩
      unfold point
      rw [←ex,Int.toNat_of_nonneg jp.le,←de]
      rcases sign with rfl|rfl <;> ring
    obtain ⟨b,hb,eb,ub⟩ := code pu du
    obtain ⟨c,hc,ec,vc⟩ := code pv dv
    have mem {k j : ℤ} (hk : 0<k) (lt : k<j) (last : e*j≤a+d*((s:ℤ)-2)) :
        ({point i k.toNat,point i j.toNat}:Finset ℤ)∈(Finset.Icc 2 7).biUnion blocks := by
      obtain ⟨jj,ii⟩ := index pos ha far ex (by omega) last
      exact Finset.mem_biUnion.mpr ⟨_,jj,Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr ii,
        Finset.mem_image.mpr ⟨k.toNat,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩⟩⟩
    rcases lt_or_gt_of_ne (show b≠c by rintro rfl; exact ne (ub.symm.trans vc)) with lt|lt
    · simpa only [eq,ub,vc] using mem hb lt (ec ▸ bv)
    simpa only [eq,ub,vc,Finset.pair_comm v u] using mem hc lt (eb ▸ bu)
  have cost := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have has : x∈S\U := Finset.mem_sdiff.mpr ⟨xs,fun h => out (sub h)⟩
  have incU : PointTriples S U x⊆Pool S :=
    (Finset.subset_biUnion_of_mem (PointTriples S U) has).trans (point_union_subset S U)
  rw [Finset.card_powersetCard,size,Nat.choose_two_right,
    ←point_triples_card (S:=S) (Finset.mem_sdiff.mp has).2] at cost
  have := Finset.card_le_card incU
  have lhs : (s-1)*(s-1-1)=(s-4)^2+5*(s-4)+6 := by
    rw [show s-1=s-4+3 by omega,show s-4+3-1=s-4+2 by omega]; ring
  omega

end
end JSP233.GradeRare
