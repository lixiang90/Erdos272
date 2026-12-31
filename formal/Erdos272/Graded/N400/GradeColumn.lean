module

public import Erdos272.Counting.N2300.ClippedDemand
public import Erdos272.Counting.N1200.DescentTriangle
import all Erdos272.Counting.N2300.ClippedDemand

@[expose] public section
namespace JSP233.GradeColumn
open StaircaseGeometry StaircaseCertificate StaircaseSupply StaircaseTailBridge29
open CoprimeDensity52 TotientRows208 ClippedLoss LocalizedMiddle208 MiddleJoint51
open DescentTriangle SymmetricSieve
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {C : Finset (ℕ×ℕ)} {a b : ℕ}

private theorem at_zero (f : ℕ → ℕ) (k : ℕ) :
    (∑ r∈Finset.range (k+1),f r)=f 0+∑ r∈Finset.Icc 1 k,f r := by
  rw [show Finset.range (k+1)=insert 0 (Finset.Icc 1 k) by
    ext r; simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]

private theorem side (k : ℕ) : LeftSupply k+min k 2=phi k := by
  by_cases two : 2≤k
  · rw [min_eq_right two,StaircaseTail.leftSupply_add_two _ two,
      at_zero,Nat.totient_zero,zero_add]
    rfl
  interval_cases k <;> decide +kernel

/-- Complete the diagram first. The corrections at sides zero and one
are the lengths of the initial segments cut off at two. -/
private theorem complete_count (ne : C.Nonempty) :
    (ValidDown C).card+phi (Height C)+phi (Width C)+(coprimeRectangle (Width C) (Height C)).card ≤
      (PrimitivePool (Family C)).card+Height C*Width C+Height C+Width C := by
  let h := Height C
  let w := Width C
  have cols := Finset.sum_le_sum (s:=Finset.Icc 1 w) (fun r hr =>
    ClippedDemand.column (Finset.mem_Icc.mp hr).1 (profile_height_bound C r))
  have corr : (∑ r∈Finset.Icc 1 w,if r≤2 then 1 else 0)=min w 2 := by
    rw [←Finset.sum_filter,show (Finset.Icc 1 w).filter (fun r => r≤2)=Finset.Icc 1 (min w 2) by
      ext r; simp only [Finset.mem_filter,Finset.mem_Icc];omega]
    simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,corr,Finset.sum_add_distrib,
    Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul] at cols
  have rows : (coprimeRectangle w h).card=∑ r∈Finset.Icc 1 w,(Row r h).card := by
    exact_mod_cast actual_rectangle_rows w h
  rw [←rows,Nat.mul_add,Nat.mul_one,Nat.mul_comm w (Height C)] at cols
  have eq := down_pool_card C
  have zero : Profile C 0=Height C+1 := by rw [profile_zero_eq_height C ne]
  rw [down_primitivePool_eq,zero,Nat.add_sub_cancel,at_zero] at eq
  simp only [lt_self_iff_false,ite_false,zero_add] at eq
  have strip : (∑ r∈Finset.Icc 1 (Width C),if 0<r then MixedSupply (Profile C r-1) r else 0)=
      ∑ r∈Finset.Icc 1 (Width C),MixedSupply (Profile C r-1) r :=
    Finset.sum_congr rfl (fun r hr => ite_eq_left (Finset.mem_Icc.mp hr).1)
  rw [strip] at eq
  rw [validDown_card_sum,at_zero,zero]
  rw [←side,←side]
  dsimp only [h,w] at cols
  omega

private theorem axis (k : ℕ) :
    (phi k:ℝ)=((UpperTriangle 0 k).card:ℝ)+(if 0<k then 1 else 0) := by
  by_cases pos : 0<k
  · have split : Finset.Icc 1 k=insert 1 (Finset.Icc 2 k) := by
      ext i; simp only [Finset.mem_Icc,Finset.mem_insert];omega
    rw [phi,actual_triangle_totient,split,Finset.sum_insert (by simp),Nat.totient_one,
      Nat.cast_add,Nat.cast_one,ite_eq_left pos,add_comm]
    rfl
  rw [show k=0 by omega,actual_triangle_totient]
  simp [phi,TotientTriangle]

/-- The diagonal correction also covers a diagram lying entirely
on the positive half-line. -/
private theorem supply (le : a≤b) (pos : 2≤b) (hi : b≤698) :
    28787/100000*((a:ℝ)^2+b^2)+16/25*a*b-((b:ℝ)-a)/2+1≤
      (phi a:ℝ)+phi b+(coprimeRectangle a b).card := by
  have aa := diagonal (le.trans (hi.trans (by decide)))
  have bb := diagonal (hi.trans (by decide))
  have cc := complete le
  have tr := translated le (hi.trans (by decide))
  rw [axis,axis]
  by_cases first : 0<a
  · rw [ite_eq_left first] at aa cc ⊢
    rw [ite_eq_left (show 0<b by omega)] at bb ⊢
    linarith only [aa,bb,cc,tr]
  have base : a=0 := by omega
  subst a
  rw [ite_eq_left (show 0<b by omega)] at bb ⊢
  norm_num only [Nat.cast_zero,zero_pow,zero_add,mul_zero,zero_mul,sub_zero,lt_self_iff_false,ite_false] at cc ⊢
  linarith only [bb,cc,show (2:ℝ)≤b by exact_mod_cast pos,sq_nonneg (b:ℝ),
    Nat.cast_nonneg (α:=ℝ) (UpperTriangle 0 0).card]

/-- Every occupied column extends at least k steps to the right.
Complete the first k missing columns below a point of maximum height.
Of the cells of positive height, only (1,0), (1,1), (2,0) can be invalid. -/
private theorem skipped {k : ℕ} (ne : C.Nonempty) (valid : ∀p∈C,Valid p)
    (pk : 0<k) (long : ∀p∈C,k≤p.2) :
    C.card+Height C*k≤(ValidDown C).card+3 ∧
    C.card+Height C*k+2≤Height C*Width C+Height C+Width C := by
  let U := Finset.Icc 1 (Height C) ×ˢ Finset.range k
  have eq : U.card=Height C*k := by simp [U]
  have dis : Disjoint C U := Finset.disjoint_left.mpr fun p hp hu =>
    (Finset.mem_range.mp (Finset.mem_product.mp hu).2).not_ge (long p hp)
  rw [←eq,←Finset.card_union_of_disjoint dis]
  obtain ⟨x,hx,ext⟩ := Finset.exists_mem_eq_sup C ne Prod.fst
  change Height C=x.1 at ext
  have kw := (long x hx).trans (show x.2≤Width C from Finset.le_sup (f:=Prod.snd) hx)
  have within : C∪U⊆Down C := by
    refine Finset.union_subset (subset_down C) ?_
    intro p hp
    obtain ⟨i,j⟩ := Finset.mem_product.mp hp
    exact (mem_down C p).mpr ⟨x,hx,(Finset.mem_Icc.mp i).2.trans_eq ext,
      (Finset.mem_range.mp j).le.trans (long x hx)⟩
  constructor
  · let X : Finset (ℕ×ℕ) := {(1,0),(1,1),(2,0)}
    have sub : C∪U⊆ValidDown C∪X := by
      intro p hp
      by_cases ok : Valid p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨within hp,ok⟩)
      have v := (Finset.mem_union.mp hp).resolve_left (fun h => ok (valid p h))
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp v).1).1
      apply Finset.mem_union_right
      simp only [X,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff]
      unfold Valid at ok
      omega
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans_eq
      (by rw [show X.card=3 by decide]))
  let B := Finset.range (Height C+1) ×ˢ Finset.range (Width C+1)
  have common : C∪U⊆B := by
    intro p hp
    obtain ⟨q,hq,r,s⟩ := (mem_down C p).mp (within hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (r.trans (Finset.le_sup (f:=Prod.fst) hq))),Finset.mem_range.mpr
      (Nat.lt_succ_of_le (s.trans (Finset.le_sup (f:=Prod.snd) hq)))⟩
  suffices 3≤(B \ (C∪U)).card by
    dsimp only [B] at this
    have a := Finset.card_sdiff_add_card_eq_card common
    simp only [B,Finset.card_product,Finset.card_range,Nat.add_mul,Nat.mul_add,
      Nat.one_mul,Nat.mul_one] at a
    omega
  have zero (i : ℕ) (hi : i≤2) (fit : i≤Width C) : (0,i)∈B \ (C∪U) := by
    have empty : (0,i)∉C := fun h => (by have := valid (0,i) h; simp [Valid] at this; omega)
    simp [empty,B,U,fit]
  by_cases wide : 2≤Width C
  · have inc : {(0,0),(0,1),(0,2)}⊆B \ (C∪U) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨zero 0 (by decide) (by omega),zero 1 (by decide) (by omega),zero 2 le_rfl wide⟩
    exact le_trans (by decide) (Finset.card_le_card inc)
  have up : 1≤Height C := by
    have hv := valid x hx
    unfold Valid at hv
    have : x.2≤Width C := Finset.le_sup (f:=Prod.snd) hx
    omega
  have inc : {(0,0),(0,1),(1,1)}⊆B \ (C∪U) := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    refine ⟨zero 0 (by decide) (by omega),zero 1 (by decide) (by omega),?_⟩
    have empty : (1,1)∉C := fun h => (by have := valid (1,1) h; simp [Valid] at this)
    simp [B,U,empty,show Width C=1 by omega,show k=1 by omega]
    exact up
  exact le_trans (by decide) (Finset.card_le_card inc)

/-- The same two quadratic tests work on either side of the diagonal.
s interpolates between the observed and the completed diagrams. -/
def Fits (t s q l v : ℝ) : Prop :=
  let b := (28787:ℝ)/100000
  let g := 9/25+t
  let test := fun r : ℝ => g*r≤2*b*(l+r-2*(1+t)) ∧ r^2≤4*b*(v+1+2*t-3*s)
  0≤s ∧ s≤1 ∧ 0≤t ∧ 0≤q ∧ 0≤l ∧ 0≤v ∧ g^2≤4*b*(b+q) ∧
    test (1/2+t) ∧ test (3/2+t)

theorem count {k : ℕ} {t s q l v : ℝ}
    (ne : C.Nonempty) (valid : ∀p∈C,Valid p) (fit : Fits t s q l v)
    (pk : 0<k) (long : ∀p∈C,k≤p.2) (low : Height C≤698) (hi : Width C≤698) :
    (1+t)*C.card+(s+t)*Height C*k ≤ (PrimitivePool (Family C)).card+
      q*(Height C:ℝ)^2+l*Height C+v := by
  obtain ⟨sp,sm,tp,_,_,_,quad,left,right⟩ := fit
  obtain ⟨a,b⟩ := skipped ne valid pk long
  have x := Nat.cast_le (α:=ℝ) |>.mpr a
  have y := Nat.cast_le (α:=ℝ) |>.mpr b
  have more : (C.card:ℝ)≤(ValidDown C).card := by exact_mod_cast Finset.card_le_card (subset_validDown valid)
  have big := Nat.cast_le (α:=ℝ) |>.mpr (complete_count ne)
  push_cast at x y big
  obtain ⟨p,hp⟩ := ne
  have hw : 3≤Height C+Width C := (valid p hp).trans (Nat.add_le_add
    (Finset.le_sup (f:=Prod.fst) hp) (Finset.le_sup (f:=Prod.snd) hp))
  let h : ℝ := Height C
  let w : ℝ := Width C
  let z : ℝ := 28787/100000
  have pay (r : ℝ) (test : (9/25+t)*r≤2*z*(l+r-2*(1+t)) ∧ r^2≤4*z*(v+1+2*t-3*s)) :
      (9/25+t)*h*w+(2+2*t-r)*h+r*w ≤ (z+q)*h^2+z*w^2+l*h+v+1+2*t-3*s := by
    have he := mul_le_mul_of_nonneg_right test.1 (show 0≤h from Nat.cast_nonneg _)
    have qe := mul_le_mul_of_nonneg_right quad (sq_nonneg h)
    have sq := sq_nonneg (2*z*w-(9/25+t)*h-r)
    have vt := test.2
    unfold z at *
    linarith only [he,qe,sq,vt]
  have sx := mul_le_mul_of_nonneg_left x sp
  have sy := mul_le_mul_of_nonneg_left y tp
  have sz := mul_le_mul_of_nonneg_left more (sub_nonneg.mpr sm)
  rcases le_total (Height C) (Width C) with le|le
  · have p := supply le (by omega) hi
    rw [DescentTriangle.flip] at p
    have bnd := pay _ right
    dsimp only [z,h,w] at bnd
    linarith only [sx,sy,sz,big,p,bnd]
  have p := supply le (by omega) low
  have bnd := pay _ left
  dsimp only [z,h,w] at bnd
  linarith only [sx,sy,sz,big,p,bnd]

end
end JSP233.GradeColumn
