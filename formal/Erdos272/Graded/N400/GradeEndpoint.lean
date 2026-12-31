module

public import Erdos272.Graded.N400.GradeCrossing
import all Erdos272.Counting.N712.GapCoreMoment

@[expose] public section
namespace JSP233.GradeStrip
open StarCompletion APGeometry APCount41 PreparedClasses50 RootModel291012
open DenseDeletion40 GapCoreMoment
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {N c L R m k h : ℕ} {z f y : ℝ} {P T : Finset ℤ} {F : Finset (Finset ℤ)}

def prior (k : ℕ) (z : ℝ) : ℝ :=
  if k=0 then z else if k=2 then 0 else if k=3 then 1/4 else 13/36

private theorem weights (row : Row m z f y) (key : k=0 ∨ 2≤k ∧ k≤m) :
    (∑ d∈Finset.Icc 2 m,(1:ℝ)/(d:ℝ)^2)=z ∧
    (∑ d∈Finset.Icc 2 m,(if k=0 ∨ d<k then 1/(d:ℝ)^2 else 0))=prior k z ∧
    (∑ d∈Finset.Icc 2 m,(1:ℝ)/d)≤f ∧ (Finset.Icc 2 m).card≤3 := by
  have d : (Finset.Icc 2 4:Finset ℕ)={2,3,4} := by decide
  have e : (Finset.Icc 2 3:Finset ℕ)={2,3} := by decide
  have a : k=0 ∨ k=2 ∨ k=3 ∨ k=4 := by
    rcases row with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  rcases row with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,_⟩ <;>
    rcases a with rfl|rfl|rfl|rfl <;> first | omega | norm_num [d,e,prior]

private theorem bound {d u b : ℕ} (pos : 0<d) (le : u≤L) (eq : b=N-R) (rn : R≤N) :
    ((((L-u)/d+1)*(b/d+1):ℕ):ℝ)≤
      (L:ℝ)*((N:ℝ)-R)*(1/(d:ℝ)^2)-(u:ℝ)*((N:ℝ)-R)*(1/(d:ℝ)^2)+
      (L+((N:ℝ)-R))*(1/(d:ℝ))+1 := by
  have dp : 0<(d:ℝ) := by exact_mod_cast pos
  have col (a : ℕ) : ((a/d+1:ℕ):ℝ)≤(a:ℝ)/d+1 := by
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left ((le_div_iff₀ dp).mpr (by exact_mod_cast Nat.div_mul_le_self a d)) _
  have p := mul_le_mul (col (L-u)) (col b) (by positivity) (by positivity)
  rw [Nat.cast_sub le,eq,Nat.cast_sub rn] at p
  rw [Nat.cast_mul,eq]
  have q : 0≤(u:ℝ)/d := by positivity
  simp only [div_eq_mul_inv,←inv_pow] at p q ⊢
  linarith only [p,q]

/-- There is one common residue per stride. Count starts from c only
before the first crossing and use the full range afterwards. -/
private theorem rectangle (g : Start N c L R F P T) (row : Row m z f y)
    (cross : Cross N c m k F) {A : Finset (Finset ℤ)} (sub : A⊆aps F c)
    (steps : ∀ S∈A,Step S∈Finset.Icc 2 m) :
    (A.card:ℝ)≤z*L*((N:ℝ)-R)-prior k z*c*((N:ℝ)-R)+f*(L+((N:ℝ)-R))+3 := by
  have part : (A.card:ℝ)=∑ d∈Finset.Icc 2 m, ((A.filter (fun S => Step S=d)).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (show Set.MapsTo Step (↑A : Set (Finset ℤ))
      (Finset.Icc 2 m) from steps)
  let B := (N:ℝ)-R
  have each (d : ℕ) (hd : d∈Finset.Icc 2 m) :
      ((A.filter (fun S => Step S=d)).card:ℝ) ≤
        (L:ℝ)*B*(1/(d:ℝ)^2)-(c:ℝ)*B*(if k=0 ∨ d<k then 1/(d:ℝ)^2 else 0)+
        (L+B)*(1/(d:ℝ))+1 := by
    let U := A.filter fun S => Step S=d
    let a := if k=0 ∨ d<k then c else 0
    have ss : U⊆aps F c := (Finset.filter_subset _ _).trans sub
    have u : U⊆F := fun _ hs => (data (ss hs)).1
    have ap (S) (hs : S∈U) := (data (ss hs)).2.1
    have left : a≤L := by unfold a; split <;> have := g.root_left <;> omega
    have co : U.card≤((L-a)/d+1)*((N-R)/d+1) := by
      apply CoverParity.rectangle (N:=N) (L:=L) (k:=a) (R:=R) (F:=U)
        ⟨fun S hs => g.legal.1 S (u hs),fun S hs T ht => g.legal.2 S (u hs) T (u ht)⟩
        (fun S hs => isAP_nonempty (ap S hs))
      · intro S hs
        obtain ⟨_,p,hp⟩ := actual_step (ap S hs)
        exact ⟨p,by simpa only [(Finset.mem_filter.mp hs).2] using hp⟩
      · intro S hs
        have st := (Finset.mem_filter.mp hs).2
        unfold a
        split
        · rename_i h
          exact (cross.shift _ (ss hs) (st.le.trans (Finset.mem_Icc.mp hd).2) (by rw [st];exact h)).le
        have := (mem_ground N _).mp (g.legal.1 S (u hs) (low_spec (isAP_nonempty (ap S hs))).1)
        omega
      · exact fun S hs => sides g (ss hs)
    have dim := Finset.mem_Icc.mp hd
    have price := (Nat.cast_le (α:=ℝ) |>.mpr co).trans
      (bound (by omega : 0<d) left rfl g.right_ground)
    unfold B
    unfold a at price
    split_ifs at price ⊢ <;> simpa only [Nat.cast_zero,mul_zero,zero_mul] using price
  have sum := Finset.sum_le_sum each
  obtain ⟨p,q,r,s⟩ := weights row cross.key
  rw [←part,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,p,q,Finset.sum_const,nsmul_eq_mul,mul_one] at sum
  have pos : 0≤(L:ℝ)+B := add_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  unfold B at sum pos
  linarith only [sum,mul_le_mul_of_nonneg_left r pos,show ((Finset.Icc 2 m).card:ℝ)≤3 by exact_mod_cast s]

/-- The same exception count occurs here and in Gate.
A is a lower bound on the proportion in every avoiding member. -/
def Head (n l b c z f w A E Q : ℝ) : Prop :=
  let base := z*l*b-w*c*b+f*(l+b)+3+E
  Q≤base+(l-c)*(b+1) ∧ Q≤base+(l-c)*((1-A)*n-c+3/2)-(l-c)^2/2

theorem head {a : ℝ} (g : Start N c L R F P T) (row : Row m z f y)
    (cross : Cross N c m k F) (size : a*N≤(h:ℝ)+1)
    (large : ∀ S∈F,(c:ℤ)∉S → h<S.card) :
    Head N L ((N:ℝ)-R) c z f (prior k z) a
      ((Omitted N c F).card+(HighSteps F c m).card) (Avoiders F (c:ℤ)).card := by
  let A := aps F c
  let U := A.filter (fun S => Step S=1)
  let V := A.filter (fun S => Step S≠1)
  let X := V.filter (fun S => Step S≤m)
  have us : U⊆A := Finset.filter_subset _ _
  have vs : V⊆A := Finset.filter_subset _ _
  have xs : X⊆V := Finset.filter_subset _ _
  have rect := rectangle g row cross (xs.trans vs) (by
    intro S hs
    have pos := (actual_step (data (vs (xs hs))).2.1).1
    have ne : Step S≠1 := (Finset.mem_filter.mp (xs hs)).2
    exact Finset.mem_Icc.mpr ⟨by omega,(Finset.mem_filter.mp hs).2⟩)
  have split : (Avoiders F (c:ℤ)).card=(Omitted N c F).card+A.card := by
    have r := Finset.card_filter_add_card_filter_not (s:=Avoiders F (c:ℤ)) IsAP
    unfold Omitted
    rw [←RootModel291012.avoiding_eq_omitted g.root,add_comm,←r]
    congr 2 <;> ext S <;> simp only [A,aps,Avoiders,Finset.mem_filter] <;> tauto
  have total : ((Avoiders F (c:ℤ)).card:ℝ)≤(Omitted N c F).card+
      (HighSteps F c m).card+U.card+X.card := by
    have small : V⊆X∪HighSteps F c m := by
      intro S hs
      by_cases good : Step S≤m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,good⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨vs hs,good⟩)
    have h := (Finset.card_le_card small).trans (Finset.card_union_le _ _)
    have sum : U.card+V.card=A.card := Finset.card_filter_add_card_filter_not _
    exact_mod_cast (show (Avoiders F (c:ℤ)).card≤(Omitted N c F).card+
      (HighSteps F c m).card+U.card+X.card by omega)
  have unit := unit_count g.root_left.le (g.root_left.le.trans g.left_right) g.right_ground
    (U:=U) (fun S hs => g.legal.1 S (data (us hs)).1) (fun S hs => (data (us hs)).2.2)
    (fun S hs => ⟨(data (us hs)).2.1,(Finset.mem_filter.mp hs).2⟩) (fun S hs => sides g (us hs))
  have u := Nat.cast_le (α:=ℝ) |>.mpr unit
  have tri := unit_triangle g large
  change 2*U.card+(L-c)*(L-c)≤2*(N-c-h)*(L-c)+(L-c) at tri
  have high := Nat.cast_le (α:=ℝ) |>.mpr tri
  have cl := g.root_left
  have lr := g.left_right
  have rn := g.right_ground
  have cover : P⊆Finset.Icc (L:ℤ) (N:ℤ) := fun x hx => Finset.mem_Icc.mpr
    ⟨g.right_lower _ hx,((mem_ground _ _).mp (g.legal.1 _ (Finset.mem_sdiff.mp g.right_member).1 hx)).2⟩
  have long := (large _ (Finset.mem_sdiff.mp g.right_member).1 g.right_avoids).trans_le
    (Finset.card_le_card cover)
  rw [Int.card_Icc] at long
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_sub cl.le,
    Nat.cast_sub rn,Nat.cast_sub (by omega : h≤N-c),Nat.cast_sub (by omega : c≤N)] at u high
  have pay := mul_le_mul_of_nonneg_right size (sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast cl.le))
  constructor <;> linarith only [u,high,total,rect,pay]

end
end JSP233.GradeStrip
