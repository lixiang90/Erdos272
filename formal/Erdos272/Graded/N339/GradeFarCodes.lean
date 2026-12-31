module

public import Erdos272.Graded.N339.GradeFarSpan
import all Erdos272.Core.N736.TwoMarksTriples

@[expose] public section
namespace JSP233.GradeDistant
open StarCompletion APGeometry APCount41 IntrinsicTriples208 ActualAPCount208 TripleCodes208
open SourceBridge208 NearAP36 ActualRun200000 CoreNormal200000 PairPool200000
open ActualCorePairs200000 CorePairHull200000 RunTrace200000 GradeOrbit
open TwoMarksSieve
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d p x y z a b c g w : ℤ} {S P Q R : Finset ℤ} {E : ℕ}

def width (a e E : ℕ) := e+(a-1)/(E+1)

private theorem fixed (ap : APAt d p P) (aligned : S⊆line S d p)
    (out : x∈S\P) (aP : a∈P) (lt : a<x) : ∀ z∈P,z<x := by
  obtain ⟨xs,no⟩ := Finset.mem_sdiff.mp out
  obtain ⟨_,_,_,mem⟩ := ap
  have h := (mem a).mp aP
  intro z hz
  have g := (mem z).mp hz
  by_contra! le
  exact no ((mem x).mpr ⟨by omega,by omega,(Finset.mem_filter.mp (aligned xs)).2⟩)

private theorem covered (ap : APAt d p P) (sub : P⊆S) (aligned : S⊆line S d p)
    (far : ¬Close E S P d) (lt : x<y) (hx : x∈S\P) (hy : y∈S\P) :
    (P.filter (fun z => ({z,x,y} : Finset ℤ)∉Pool S)).card≤
      (width P.card (S\P).card E).choose 2 := by
  let L := width P.card (S\P).card E
  let D := Finset.Icc 1 L
  let Z (j i : ℤ) :=
    if ∀ z∈P,z<x then x-i*((y-x)/(j-i))
    else if ∀ z∈P,z<y then x+i*((y-x)/j)
    else x+j*((y-x)/i)
  let V (j : ℕ) := (Finset.Ico (1:ℤ) j).image (Z j)
  have v (j : ℕ) (hj : j∈D) : (V j).card≤j-1 := by
    have := (Finset.mem_Icc.mp hj).1
    exact Finset.card_image_le.trans (by rw [Int.card_Ico];omega)
  have total (q : ℕ) : (∑ j∈Finset.Icc 1 q,(j-1))=q.choose 2 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_Icc_succ_top (by omega),ih,Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1=2 by rfl]
      omega
  apply le_trans _ (total L).le
  apply le_trans _ (Finset.card_biUnion_le.trans (Finset.sum_le_sum v))
  apply Finset.card_le_card
  intro z hz
  obtain ⟨zp,no⟩ := Finset.mem_filter.mp hz
  obtain ⟨xs,xp⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨ys,yp⟩ := Finset.mem_sdiff.mp hy
  have zx : z≠x := by rintro rfl; exact xp zp
  have zy : z≠y := by rintro rfl; exact yp zp
  obtain ⟨R,hR,all,up⟩ : ∃ R : Finset ℤ, IsAP R ∧ ({z,x,y} : Finset ℤ)⊆R ∧ R⊆S := by
    by_contra miss
    exact no (mem_pool.mpr ⟨Finset.insert_subset_iff.mpr ⟨sub zp,
      Finset.insert_subset_iff.mpr ⟨xs,Finset.singleton_subset_iff.mpr ys⟩⟩,
      by simp [zx,zy,lt.ne],miss⟩)
  obtain ⟨g,w,run,_⟩ := (isAP_iff_exists_APAt _).mp hR
  have xr := all (show x∈({z,x,y} : Finset ℤ) by simp)
  have yr := all (show y∈({z,x,y} : Finset ℤ) by simp)
  have zr := all (Finset.mem_insert_self ..)
  have bound : R.card≤L+1 := span ap aligned far run up hx xr zr zp
  have mark (i j : ℤ) (pos : 0 < i) (less : i<j) (hi : j<R.card) (eq : Z j i=z) :
      z∈D.biUnion V := by
    refine Finset.mem_biUnion.mpr ⟨j.toNat,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
    rwa [Int.toNat_of_nonneg (by omega)]
  rcases lt_or_gt_of_ne zx with left|right
  · obtain ⟨i,j,pos,less,hi,u,f⟩ := indices run zr xr yr left lt
    apply mark i j pos less hi
    unfold Z
    rw [ite_eq_left (fixed ap aligned hx zp left),show y-x=(j-i)*g by rw [sub_mul];omega,
      Int.mul_ediv_cancel_left _ (by omega : j-i≠0)]
    omega
  have nx : ¬∀ z∈P,z<x := fun h => right.not_ge (h z zp).le
  rcases lt_or_gt_of_ne zy with middle|last
  · obtain ⟨i,j,pos,less,hi,u,f⟩ := indices run xr zr yr right middle
    apply mark i j pos less hi
    unfold Z
    rw [ite_eq_right nx,ite_eq_left (fixed ap aligned hy zp middle),f,
      Int.mul_ediv_cancel_left _ (by omega : j≠0)]
    omega
  obtain ⟨i,j,pos,less,hi,u,f⟩ := indices run xr yr zr lt last
  apply mark i j pos less hi
  unfold Z
  rw [ite_eq_right nx,ite_eq_right (show ¬∀ z∈P,z<y from fun h => last.not_ge (h z zp).le),u,
    Int.mul_ediv_cancel_left _ (by omega : i≠0)]
  omega

theorem joined (ap : APAt d p P) (sub : P⊆S) (aligned : S⊆line S d p)
    (far : ¬Close E S P d) (lt : x<y) (hx : x∈S\P) (hy : y∈S\P) :
    P.card-(width P.card (S\P).card E).choose 2≤(Joined S P {x,y}).card := by
  let G (z : ℤ) := ({z,x,y} : Finset ℤ)
  let A := P.filter fun z => G z∈Pool S
  have lim : P.card-(width P.card (S\P).card E).choose 2≤A.card := by
    have b := covered ap sub aligned far lt hx hy
    have eq := Finset.card_filter_add_card_filter_not (s:=P) (fun z => G z∈Pool S)
    unfold A
    unfold G at eq ⊢
    omega
  refine lim.trans (Finset.card_le_card_of_injOn G ?_ ?_)
  · intro z h
    obtain ⟨hz,hq⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hq,TwoMarksSieve.recover
      (Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩) hz⟩
  intro i hi j _ eq
  have m : i∈G j := eq ▸ Finset.mem_insert_self _ _
  have ip := (Finset.mem_filter.mp hi).1
  simp only [G,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with e|e|e
  · exact e
  · exact False.elim ((Finset.mem_sdiff.mp hx).2 (e ▸ ip))
  · exact False.elim ((Finset.mem_sdiff.mp hy).2 (e ▸ ip))

end
end JSP233.GradeDistant
