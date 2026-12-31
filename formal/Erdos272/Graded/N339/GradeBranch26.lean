module

public import Erdos272.Graded.N339.GradeStretchHigh
public import Erdos272.Graded.N339.GradeBranchPairs

@[expose] public section
namespace JSP233.GradeBranch
open StarCompletion PrivatePairExistence SparseSmall39 IntrinsicTriples208
open GradeBelow (omitted First)
open GradeOrbit (endMark packedAt)
open GradeRing (rate near)
open CenterFill (grid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

variable {F A : Finset (Finset ℤ)} {T : Finset ℤ} {c : ℤ}

/-- The two levels are nested in the price, without any requirement
that the choices of maximum cores coincide. -/
private theorem layers {a b : ℕ} (law : Legal (Ground 295) A)
    (bad : ∀ S∈A,¬IsAP S) (sz : ∀ S∈A,26≤S.card)
    (small : a=5 ∨ ∀ S∈A,∀ U∈A,3≤(S∩U).card)
    (less : b=4 ∨ ∀ S∈A,∀ U∈A,3≤(S∩U).card) :
    244*A.card≤(∑ S∈A,(Pool S).card)+21*(2*(4+a)*11)+37*(2*(3+b)*11) := by
  have cap {E e : ℕ} (test : e=E+1 ∨ ∀ S∈A,∀ U∈A,3≤(S∩U).card) :
      (A.filter (endMark 26 E)).card≤2*(E+e)*11 := by
    have inc : A.filter (endMark 26 E)⊆A := Finset.filter_subset _ _
    exact packedAt (by decide : 0<26)
      (n:=295) ⟨fun S h => law.1 S (inc h),fun S h T k => law.2 S (inc h) T (inc k)⟩
      (test.imp_right fun z S h T k => z S (inc h) T (inc k))
      (fun _ h => (Finset.mem_filter.mp h).2)
  have upper : rate 26 4 244 := by decide +kernel
  have lower : rate 26 3 223 := by decide +kernel
  have localCost (S) (hs : S∈A) :
      244≤(Pool S).card+(if endMark 26 4 S then 21 else 0)+
        (if endMark 26 3 S then 37 else 0) := by
    have base : 186≤(Pool S).card := UniformCardPool20258.pool_floor
      (by decide : 295≤2^18) (law.1 S hs) (bad S hs) (by decide : 4≤26)
      (by decide) (sz S hs) (by decide +kernel)
    have h1 := near (by decide) (by decide) (by decide) (law.1 S hs) (bad S hs) (sz S hs) upper
    have h2 := near (by decide) (by decide) (by decide) (law.1 S hs) (bad S hs) (sz S hs) lower
    split_ifs with hi lo
    · omega
    · have := not_lt.mp (mt h2 lo);omega
    · have := not_lt.mp (mt h1 hi);omega
    have := not_lt.mp (mt h1 hi);omega
  have sum := Finset.sum_le_sum localCost
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,
      Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,
      Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul] at sum
  change 244*A.card≤(∑ S∈A,(Pool S).card)+(A.filter (endMark 26 4)).card*21+
    (A.filter (endMark 26 3)).card*37 at sum
  have t := cap (E:=4) small
  have u := cap (E:=3) less
  omega

private theorem reject {a b w : ℕ} (law : Legal (Ground 295) F)
    (bad : B 295<F.card) (cut : First 295 F 26 c T)
    (short : (brief F 4).card≤w)
    (u : a=5 ∨ ∀ S∈omitted F c,∀ R∈omitted F c,3≤(S∩R).card)
    (v : b=4 ∨ ∀ S∈omitted F c,∀ R∈omitted F c,3≤(S∩R).card)
    (budget : grid 295 4 244 0+6000000*(243*DegreeBudget 295 26+244*w+
      21*(2*(4+a)*11)+37*(2*(3+b)*11))<6000000*244*(B 295+1)) : False := by
  let C := CrookedMembers F
  let R := RootPart C c
  let D := omitted F c
  have sub : D⊆C := Finset.filter_subset _ _
  have inc : D⊆F := sub.trans (Finset.filter_subset _ _)
  have part : R.card+D.card=C.card := Finset.card_filter_add_card_filter_not _
  have used : (∑ S∈R,(Pool S).card)+(∑ S∈D,(Pool S).card)=GradeFresh.used C :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have root : R.card≤∑ S∈R,(Pool S).card := by
    apply le_trans (b:=∑ _S∈R,1) (by simp)
    apply Finset.sum_le_sum
    intro S hs
    obtain ⟨m,cr⟩ := Finset.mem_filter.mp (show S∈C from (Finset.mem_filter.mp hs).1)
    exact GradeAvoiders.one_triple (by decide : 295≤2^18) (law.1 S m) cr
      (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) m)
  have high := layers (A:=D) ⟨fun S h => law.1 S (inc h),fun S h U k => law.2 S (inc h) U (inc k)⟩
    (fun _ hs => (Finset.mem_filter.mp (sub hs)).2)
    (fun S hs => cut.earlier S (sub hs) (Finset.mem_filter.mp hs).2) u v
  have count : R.card≤DegreeBudget 295 T.card :=
    MixedOmitter20258.actual_degree law (Finset.mem_filter.mp cut.omitter).1 cut.misses
  rw [cut.size] at count
  have bill := trimBy (by decide) law (by decide : 0+(295+1)/2≤244) short
  rw [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at bill
  change 6000000*(244*F.card+GradeFresh.used C) ≤
    grid 295 4 244 0+6000000*244*(C.card+w) at bill
  omega

theorem exclude (law : Legal (Ground 295) F) (bad : B 295<F.card)
    (cut : First 295 F 26 c T) : False := by
  have short (S) (hs : S∈F) (len : S.card≤4) : c∈S := by
    by_contra out
    have many := GradeFresh.replaceShort (by decide) (by decide) law bad hs out (by omega)
    obtain ⟨U,hu⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt many)
    obtain ⟨cr,small⟩ := Finset.mem_filter.mp hu
    obtain ⟨a,no⟩ := Finset.mem_filter.mp cr
    obtain ⟨mem,miss⟩ := Finset.mem_filter.mp a
    have := cut.earlier U (Finset.mem_filter.mpr ⟨mem,no⟩) miss
    change U.card<25 at small
    omega
  have bill := lines law short (Finset.mem_filter.mp cut.omitter).1 cut.misses
  rw [cut.size] at bill
  by_cases few : (pairs F).card≤2
  · exact reject (a:=5) (b:=4) (w:=236) law bad cut (by omega)
      (.inl rfl) (.inl rfl) (by decide +kernel)
  have join (S) (hs : S∈omitted F c) (U) (hu : U∈omitted F c) : 3≤(S∩U).card := by
    obtain ⟨cS,mS⟩ := Finset.mem_filter.mp hs
    obtain ⟨cU,mU⟩ := Finset.mem_filter.mp hu
    exact (show 3≤(pairs F).card by omega).trans
      (meet law short (Finset.mem_filter.mp cS).1 mS (Finset.mem_filter.mp cU).1 mU)
  have bound : (brief F 4).card≤260 := by
    have t := GradeWindow.short_lines (A:=brief F 4) (d:=4) cut.misses (by
      intro S hs
      obtain ⟨ap,sz⟩ := Finset.mem_filter.mp hs
      obtain ⟨m,h⟩ := Finset.mem_filter.mp ap
      have key := short S m sz
      exact ⟨h,key,sz,isAP_nonempty (law.2 S m T (Finset.mem_filter.mp cut.omitter).1
        (by rintro rfl;exact cut.misses key))⟩)
    rw [cut.size] at t
    exact t.trans (by decide +kernel)
  exact reject (a:=0) (b:=0) law bad cut bound (.inr join) (.inr join) (by decide +kernel)

end JSP233.GradeBranch
