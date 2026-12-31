module

public import Erdos272.Graded.N400.GradeLayers
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
namespace JSP233.GradeRank
open StarCompletion PrivatePairExistence Density41 AnchorCompletion38
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

private theorem compare (S T U : Finset ℤ) :
    (S∩U).card+(S∩T).card ≤ (T∩U).card+S.card := by
  have a : (S∩U)∩(S∩T) ⊆ T∩U := fun _ h =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h).2).2,
     (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2⟩
  have b : (S∩U)∪(S∩T) ⊆ S := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have := Finset.card_union_add_card_inter (S∩U) (S∩T)
  have := Finset.card_le_card a
  have := Finset.card_le_card b
  omega

/-- An intersecting antichain of nonprogressions with sizes at most r
and only the two extreme intersection sizes has independent incidence
vectors. The bound is simultaneous over all sizes. -/
theorem pair {N r : ℕ} {F A : Finset (Finset ℤ)}
    (lo : 4≤r) (law : Legal (Ground N) F) (sub : A⊆CrookedMembers F)
    (sizes : ∀ S∈A, S.card≤r) (many : N<A.card) (pos : 1≤N) :
    ∃ S∈A, ∃ T∈A, 2≤(S∩T).card ∧ (S∩T).card≤r-2 ∧ S≠T := by
  by_contra none
  have mem (S : ↥A) := Finset.mem_filter.mp (sub S.property)
  have size (S : ↥A) := sizes S.val S.property
  have entry (S T : ↥A) (ne : S≠T) :
      1≤(S.val∩T.val).card ∧ (S.val∩T.val).card<S.val.card ∧
      ((S.val∩T.val).card=1 ∨ (S.val∩T.val).card=r-1) := by
    have diff : S.val≠T.val := fun e => ne (Subtype.ext e)
    have ap := law.2 _ (mem S).1 _ (mem T).1 diff
    have low := Finset.card_pos.mpr (isAP_nonempty ap)
    have high : (S.val∩T.val).card<S.val.card := by
      by_contra! ge
      rw [Finset.eq_of_subset_of_card_le Finset.inter_subset_left ge] at ap
      exact (mem S).2 ap
    have mid : ¬(2≤(S.val∩T.val).card ∧ (S.val∩T.val).card≤r-2) := fun h =>
      none ⟨_,S.property,_,T.property,h.1,h.2,diff⟩
    have := size S
    exact ⟨low,high,by omega⟩
  have diag (S : ↥A) : 1<S.val.card := by
    obtain ⟨T,ht,diff⟩ := Finset.exists_mem_ne (show 1<A.card by omega) S.val
    have := entry S ⟨T,ht⟩ (fun eq => diff (congrArg Subtype.val eq.symm))
    omega
  let vec (S : ↥A) (x : ↥(Ground N)) : ℚ := if x.val∈S.val then 1 else 0
  suffices li : LinearIndependent ℚ vec by
    have := li.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe,Fintype.card_coe,ground_card] at this
    exact not_le_of_gt many this
  rw [Fintype.linearIndependent_iff]
  intro w zero
  have row (S : ↥A) : ∑ T : ↥A, ((S.val∩T.val).card:ℚ)*w T = 0 := by
    have mass (x : ℤ) (hx : x∈S.val) : (∑ T, if x∈T.val then w T else 0) = 0 := by
      have h := congrFun zero ⟨x,law.1 _ (mem S).1 hx⟩
      simpa [vec,Finset.sum_apply] using h
    have z := Finset.sum_eq_zero mass
    rw [Finset.sum_comm] at z
    convert z using 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [←Finset.sum_filter,show S.val.filter (· ∈ T.val)=S.val∩T.val by ext; simp,
      Finset.sum_const,nsmul_eq_mul]
  -- Two rows with a large intersection differ at just their diagonal positions.
  have equal (S T : ↥A) (big : 2≤(S.val∩T.val).card) : w S=w T := by
    by_cases eq : S=T
    · rw [eq]
    have a := entry S T eq
    have b := entry T S (Ne.symm eq)
    rw [Finset.inter_comm] at b
    have sr := size S
    have tr := size T
    have e (U : ↥A) : ((S.val∩U.val).card:ℚ)*w U-((T.val∩U.val).card:ℚ)*w U =
        (if S=U then w U else 0)-(if T=U then w U else 0) := by
      rw [←sub_mul]
      by_cases su : S=U
      · subst U
        rw [Finset.inter_self,Finset.inter_comm T.val,ite_eq_left rfl,ite_eq_right (Ne.symm eq),
          show S.val.card=(S.val∩T.val).card+1 by omega]
        push_cast
        ring
      by_cases tu : T=U
      · subst U
        rw [Finset.inter_self,ite_eq_right eq,ite_eq_left rfl,show T.val.card=(S.val∩T.val).card+1 by omega]
        push_cast
        ring
      have x := entry S U su
      have y := entry T U tu
      have i := compare S.val T.val U.val
      have j := compare T.val S.val U.val
      rw [Finset.inter_comm T.val S.val] at j
      rw [show (S.val∩U.val).card=(T.val∩U.val).card by omega,ite_eq_right su,ite_eq_right tu]
      simp
    have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun U _ => e U)
    rw [Finset.sum_sub_distrib, row S, row T, Finset.sum_sub_distrib] at sum
    simpa only [sub_self, Finset.sum_ite_eq, Finset.mem_univ, ite_true, eq_comm (a:=(0:ℚ)), sub_eq_zero] using sum
  let W := ∑ T, w T
  have coef (S : ↥A) : ∃ a : ℚ, 0<a ∧ W+a*w S=0 := by
    let f (T : ↥A) := ((S.val∩T.val).card:ℚ)-1
    have d : 0<f S := by
      simp only [f,Finset.inter_self,sub_pos]
      exact_mod_cast diag S
    refine ⟨∑ T, f T, Finset.sum_pos' (fun T _ => ?_) ⟨S,Finset.mem_univ _,d⟩,?_⟩
    · by_cases eq : S=T
      · exact eq ▸ d.le
      exact sub_nonneg.mpr (by exact_mod_cast (entry S T eq).1)
    unfold W
    rw [Finset.sum_mul,←Finset.sum_add_distrib,←row S]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases big : 2≤(S.val∩T.val).card
    · rw [equal S T big]
      unfold f
      ring
    have ne : S≠T := by rintro rfl; rw [Finset.inter_self] at big; exact big (diag S)
    have := (entry S T ne).1
    simp [f,show (S.val∩T.val).card=1 by omega]
  have neg (S : ↥A) (_ : S∈Finset.univ) : W*w S ≤ 0 := by
    obtain ⟨a,ha,h⟩ := coef S
    rw [show W= -(a*w S) by linarith]
    nlinarith [mul_nonneg ha.le (sq_nonneg (w S))]
  have total : W*W≤0 := by simpa only [←Finset.mul_sum] using Finset.sum_nonpos neg
  intro S
  obtain ⟨a,ha,h⟩ := coef S
  rw [show W=0 by nlinarith,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left ha.ne'

end JSP233.GradeRank
