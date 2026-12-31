module

public import Erdos272.Graded.N365.GradeBelowFrame
public import Erdos272.Graded.N400.GradeCycle

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 GradeEscape RootModel291012
open GradeCycle GradeCone GapCoreMoment ProgressionLengths20258
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {N c L R m a o j e b : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}

def threshold (n a : ℕ) := max ((n-1)/12+1) (a*n/1000)

/-- First pay all high steps at their actual maximum spans. For the
crooked part use the linear estimate or the current quadratic estimate. -/
def within (m a j e n : ℕ) :=
  let h := threshold n a
  let u := ∑ d∈Finset.Ioc m 11,tail ((n-1)/d) h
  let y := e*n*n/400000
  decide (u≤y ∧ (cap n≤y-u+1 ∨
    (35≤h ∧ GradeSeed.valid n (h+1) (max ((n+1)/2) (j*n/100)) (y-u+1))))

private theorem charge (lo : 339≤N) (hi : N≤399) (g : Frame N c L R F P T)
    (bad : B N<F.card) (prev : Beyond N c a F) (ok : within m a j e N=true) :
    (∀ S∈F,(c:ℤ)∉S → threshold N a<S.card) ∧
    ((Omitted N c F).card:ℝ)+(HighSteps F c m).card≤((e:ℝ)/1000)*N^2/400 := by
  let h := threshold N a
  let u := ∑ d∈Finset.Ioc m 11,tail ((N-1)/d) h
  let y := e*N*N/400000
  have law := g.start.legal
  have large (S) (hs : S∈F) (miss : (c:ℤ)∉S) : h<S.card := by
    have small := not_lt.mp (mt (retained lo hi law bad g.common S hs) miss)
    have step := prev S hs miss
    unfold h threshold
    omega
  refine ⟨large,?_⟩
  have high : (HighSteps F c m).card≤u := GradeMoment.high_bound (by omega) g.start
    (fun S hs ap out => g.strides S (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs,out⟩,ap⟩))
    (by unfold h threshold; omega : 1≤h) large
  unfold within at ok
  obtain ⟨room,pay⟩ := of_decide_eq_true ok
  change u≤y at room
  have few : (Omitted N c F).card≤y-u := by
    rcases pay with linear|⟨low,quad⟩
    · exact Nat.le_of_lt_succ (g.missed.trans_le linear)
    have sub : Omitted N c F⊆omitted F c := by
      intro S hs
      obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
      obtain ⟨p,cr,_⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨p,cr⟩,out⟩
    apply (Finset.card_le_card sub).trans
    rcases (omitted F c).eq_empty_or_nonempty with empty|ne
    · rw [empty,Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨S,hs,least⟩ := Finset.exists_min_image _ Finset.card ne
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
    exact Nat.le_of_lt_succ (long_bound (by omega) hi g.start.root_mem law bad
      (fun U hu small => retained lo hi law bad g.common U hu (by omega)) hs least
      (show 36≤threshold N a+1 by omega) (large S (Finset.mem_filter.mp mem).1 out) quad)
  have paid := (Nat.le_div_iff_mul_le (by decide : 0<400000)).mp
    (show (Omitted N c F).card+(HighSteps F c m).card≤e*N*N/400000 by change _≤y; omega)
  have r : (((Omitted N c F).card:ℝ)+(HighSteps F c m).card)*400000≤e*(N:ℝ)*N := by
    exact_mod_cast paid
  linarith only [r]

theorem advance (low : 360≤b) (lo : b≤N) (hi : N≤399) (g : Frame N c L R F P T)
    (bad : B N<F.card) (prev : Beyond N c a F) (rows : List Entry)
    (bounds : 1≤m ∧ m≤4 ∧ o≤600)
    (bill : (List.range' b (400-b)).all (within m a j e)=true)
    (test : checks (400/b) (658/100) (548/100) m a o e 0 rows=true) : Beyond N c o F := by
  obtain ⟨large,few⟩ := charge (by omega) hi g bad prev
    (List.all_eq_true.mp bill N (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have lim := g.start.left_right.trans g.start.right_ground
  refine GradeCycle.advance (by omega) (by omega) g.start (γ:=400/b) (α:=658/100) (β:=548/100)
    (by push_cast; linarith only [Dual1310Harmonic.bound 399 6580 (by omega : L≤399) (by decide +kernel)])
    (by
      have hh := Dual1310Harmonic.bound 132 5480 (show (N-1)/3≤132 by omega) (by decide +kernel)
      push_cast
      linarith only [hh]) ?_ ?_
    (by unfold threshold; omega : 25≤threshold N a) (le_max_right ..) large few rows bounds test
  · push_cast
    rw [le_div_iff₀ bp,one_mul]
    exact_mod_cast (show b≤400 by omega)
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ bp]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast lo) (by norm_num)

end JSP233.GradeBelow
