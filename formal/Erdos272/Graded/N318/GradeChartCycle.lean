module

public import Erdos272.Graded.N365.GradeBelowFrame
public import Erdos272.Graded.N400.GradeCycle
public import Erdos272.Graded.N318.GradeChartScale
public import Erdos272.Graded.N318.GradeChartList
public import Erdos272.Graded.N318.GradeSteppedCap
public import Erdos272.Graded.N318.GradeSlopeOrient
public import Erdos272.Graded.N339.GradeRingDense

@[expose] public section
namespace JSP233.GradeChart
open APGeometry APCount41 DenseDeletion40 HarmonicAbel29 GradeBridge GradeStrip
open GradeBelow StarCompletion PrivatePairExistence SparseSmall39 GradeEscape RootModel291012
open GradeCycle GradeCone GapCoreMoment ProgressionLengths20258
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {N c L R m a o j e : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}

def level (n a : ℕ) := max (GradeSlope.base n) (a*n/1000)

/-- First pay all high steps at their actual maximum spans. For the
crooked part use the linear estimate or the current quadratic estimate. -/
def within (m a j e n : ℕ) :=
  let h := level n a
  let u := ∑ d∈Finset.Ioc m 11,tail ((n-1)/d) h
  let y := e*n*n/400000
  decide (u≤y ∧ ((if 525≤a then n+1 else GradeTariff.amount n)≤y-u+1 ∨
    (35≤h ∧ GradeSeed.valid n (h+1) (max ((n+1)/2) (j*n/100)) (y-u+1))))

private theorem pay (lo : 290≤N) (hi : N≤338) (g : GradeSlope.Oriented N c L R F P T)
    (bad : B N<F.card) (prev : Beyond N c a F) (ok : within m a j e N=true) :
    (∀ S∈F,(c:ℤ)∉S → level N a<S.card) ∧
    ((Omitted N c F).card:ℝ)+(HighSteps F c m).card≤((e:ℝ)/1000)*N^2/400 := by
  let h := level N a
  let u := ∑ d∈Finset.Ioc m 11,tail ((N-1)/d) h
  let y := e*N*N/400000
  have law := g.start.legal
  have large (S) (hs : S∈F) (miss : (c:ℤ)∉S) : h<S.card := by
    have small := GradeSlope.initial lo hi law bad g.root S hs miss
    have step := prev S hs miss
    unfold h level
    omega
  refine ⟨large,?_⟩
  have high : (HighSteps F c m).card≤u := GradeMoment.high_bound (by omega) g.start
    (GradeSlope.strides lo hi law bad g.root)
    (by unfold h level GradeSlope.base;omega : 1≤h) large
  unfold within at ok
  obtain ⟨room,pay⟩ := of_decide_eq_true ok
  change u≤y at room
  have few : (Omitted N c F).card≤y-u := by
    have sub : Omitted N c F⊆omitted F c := by
      intro S hs
      obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
      obtain ⟨p,cr,_⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨p,cr⟩,out⟩
    apply (Finset.card_le_card sub).trans
    rcases pay with flat|⟨low,quad⟩
    · apply Nat.le_of_lt_succ
      refine lt_of_lt_of_le ?_ flat
      split
      · rename_i late
        apply GradeRing.dense (by omega) (by omega) law
        intro U hu out
        have := prev U hu out
        have := Nat.mul_le_mul_right N late
        omega
      exact GradeTariff.cap lo hi g.start.root_mem law bad g.root
    rcases (omitted F c).eq_empty_or_nonempty with empty|ne
    · rw [empty,Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨S,hs,least⟩ := Finset.exists_min_image _ Finset.card ne
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
    exact Nat.le_of_lt_succ (long_bound (by omega) (by omega) g.start.root_mem law bad
      (fun U hu small => small_root lo (by omega) law bad g.root U hu (by omega)) hs least
      (show 36≤level N a+1 by omega) (large S (Finset.mem_filter.mp mem).1 out) quad)
  have paid := (Nat.le_div_iff_mul_le (by decide : 0<400000)).mp
    (show (Omitted N c F).card+(HighSteps F c m).card≤e*N*N/400000 by change _≤y; omega)
  have r : (((Omitted N c F).card:ℝ)+(HighSteps F c m).card)*400000≤e*(N:ℝ)*N := by
    exact_mod_cast paid
  linarith only [r]

theorem advance (lo : 290≤N) (hi : N≤338) (g : GradeSlope.Oriented N c L R F P T)
    (bad : B N<F.card) (prev : Beyond N c a F) {ps : List Plan}
    (live : ∀p∈ps,Good p) (parts : List Part)
    (bounds : 1≤m ∧ m≤4 ∧ o≤600)
    (bill : (List.range' 290 49).all (within m a j e)=true)
    (test : rows ps (400/290) (633/100) (513/100) m a o e 0 parts=true) : Beyond N c o F := by
  obtain ⟨large,few⟩ := pay lo hi g bad prev
    (List.all_eq_true.mp bill N (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  let h := level N a
  have low : 25≤h := by unfold h level GradeSlope.base;omega
  have len : a*N/1000≤h := le_max_right ..
  have g := g.start
  have lbound : L≤313 := by
    have sub : P⊆Finset.Icc (L:ℤ) (N:ℤ) := fun x hx =>
      Finset.mem_Icc.mpr ⟨g.right_lower x hx,
        ((mem_ground _ _).mp (g.legal.1 P (Finset.mem_sdiff.mp g.right_member).1 hx)).2⟩
    have lim := Finset.card_le_card sub
    rw [Int.card_Icc] at lim
    have := large P (Finset.mem_sdiff.mp g.right_member).1 g.right_avoids
    omega
  obtain ⟨hl,harm⟩ := limits hi g.root_left lbound
  have mult : 1≤((400/290:ℚ):ℝ) := by norm_num
  have scale : 400≤((400/290:ℚ):ℝ)*N := by
    push_cast
    linarith only [show (290:ℝ)≤N by exact_mod_cast lo]
  have big (S) (hs : S∈F) (miss : (c:ℤ)∉S) : 26≤S.card := low.trans_lt (large S hs miss)
  have row := lookup bounds.1 bounds.2.1
  obtain ⟨k,cross⟩ := first g m
  have sz : ((a:ℝ)/1000)*N≤(h:ℝ)+1 := by
    have bound : (a:ℝ)*N≤((h:ℝ)+1)*1000 := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0<1000)).mp
        (show a*N/1000<h+1 by omega) |>.le
    linarith only [bound]
  have gate0 := gate hl lo (by omega) g big row
  have head0 := head g row cross sz large
  intro S hs miss
  by_contra! short
  have small : (S.card:ℝ)≤((o:ℝ)/1000)*N := by
    have bound : 1000*(S.card:ℝ)≤(o:ℝ)*N := by exact_mod_cast short
    linarith only [bound]
  have price := GradeChart.actual harm lo hi g
    (fun U hu out => le_trans (by decide : 4≤26) (big U hu out)) hs miss small
    (by linarith only [show (o:ℝ)≤600 by exact_mod_cast bounds.2.2]) cross.hit
  exact certify live mult scale
    (by linarith only [show (L:ℝ)≤R by exact_mod_cast g.left_right])
    (Nat.cast_nonneg _) (by exact_mod_cast g.root_left)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground)) gate0 head0 price few
    (compatible row cross.key) test

end JSP233.GradeChart
