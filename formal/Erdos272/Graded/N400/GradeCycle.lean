module

public import Erdos272.Graded.N400.GradeList
public import Erdos272.Graded.N400.GradeBridge
public import Erdos272.Graded.N400.GradeMoment

@[expose] public section
namespace JSP233.GradeCycle
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012
open HarmonicAbel29 GradeBridge GradeStrip GradeCone GapCoreMoment
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {N c L R m a o e j : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}

def Beyond (N c a : ℕ) (F : Finset (Finset ℤ)) : Prop :=
  ∀ S∈F,(c:ℤ)∉S → a*N<1000*S.card

/-- First pay for the large strides at the actual ground size. Only
the unspent part of the quadratic allowance can pay for exceptions. -/
def bill (m a j e : ℕ) : Bool :=
  (List.range' 400 299).all fun n =>
    let h := max (initial n) (a*n/1000)
    let b := e*n*n/400000
    let u := ∑ d∈Finset.Ioc m 11,ProgressionLengths20258.tail ((n-1)/d) h
    decide (u≤b ∧ GradeSeed.valid n (h+1) (max ((n+1)/2) (j*n/100)) (b-u+1))

private theorem exceptions (lo : 400≤N) (hi : N<699) (g : Start N c L R F P T)
    (base : ∀ S∈F,(c:ℤ)∉S → initial N<S.card) (prev : Beyond N c a F)
    (ok : bill m a j e=true) :
    ((Omitted N c F).card:ℝ)+(HighSteps F c m).card≤((e:ℝ)/1000)*N^2/400 := by
  let h := max (initial N) (a*N/1000)
  let u := ∑ d∈Finset.Ioc m 11,ProgressionLengths20258.tail ((N-1)/d) h
  let b := e*N*N/400000
  have big (S) (hs : S∈F) (miss : (c:ℤ)∉S) : h<S.card := by
    have := base _ hs miss
    have := prev _ hs miss
    unfold h
    omega
  have low : 35≤h := by unfold h initial;split <;> omega
  obtain ⟨room,test⟩ := of_decide_eq_true (List.all_eq_true.mp ok N
    (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  change u≤b at room
  have cap : (Omitted N c F).card≤b-u :=
    charge lo hi g base test (by change 36≤h+1; omega) big
  have more : (HighSteps F c m).card≤u :=
    GradeMoment.high_bound (by omega) g (spacing lo hi g base) (by omega : 1≤h) big
  have paid : 400000*((Omitted N c F).card+(HighSteps F c m).card)≤e*N*N := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0<400000)).mp (by change _≤b; omega)
  have real : 400000*(((Omitted N c F).card:ℝ)+(HighSteps F c m).card)≤e*(N:ℝ)*N := by
    exact_mod_cast paid
  linarith only [real]

/-- Normalize the linear endpoint costs by γ, keeping the actual
quadratic exception count. The length increment is uniform in N. -/
theorem advance {γ α β : ℚ} {h : ℕ} (lo : 290≤N) (hi : N<699) (g : Start N c L R F P T)
    (hl : Harmonic L≤α) (harm : Harmonic ((N-1)/3)≤β)
    (mult : 1≤(γ:ℝ)) (scale : 400≤(γ:ℝ)*N) (low : 25≤h) (len : a*N/1000≤h)
    (large : ∀ S∈F,(c:ℤ)∉S → h<S.card)
    (few : ((Omitted N c F).card:ℝ)+(HighSteps F c m).card≤((e:ℝ)/1000)*N^2/400)
    (rows : List Entry) (bounds : 1≤m ∧ m≤4 ∧ o≤600)
    (tested : checks γ α β m a o e 0 rows=true) : Beyond N c o F := by
  have big (S) (hs : S∈F) (miss : (c:ℤ)∉S) : 26≤S.card := low.trans_lt (large S hs miss)
  have row := lookup bounds.1 bounds.2.1
  obtain ⟨k,cross⟩ := first g m
  have sz : ((a:ℝ)/1000)*N≤(h:ℝ)+1 := by
    have bound : (a:ℝ)*N≤((h:ℝ)+1)*1000 := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0<1000)).mp
        (show a*N/1000<h+1 by omega) |>.le
    linarith only [bound]
  have gate0 := gate hl lo hi g big row
  have head0 := head g row cross sz large
  intro S hs miss
  by_contra! short
  have small : (S.card:ℝ)≤((o:ℝ)/1000)*N := by
    have bound : 1000*(S.card:ℝ)≤(o:ℝ)*N := by exact_mod_cast short
    linarith only [bound]
  have price := GradeColumn.actual harm lo (by omega) g
    (fun U hu out => le_trans (by decide : 4≤26) (big U hu out)) hs miss small
    (by linarith only [show (o:ℝ)≤600 by exact_mod_cast bounds.2.2]) cross.hit
  exact run mult scale
    (by linarith only [show (L:ℝ)≤R by exact_mod_cast g.left_right])
    (Nat.cast_nonneg _) (by exact_mod_cast g.root_left)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground)) gate0 head0 price few
    (compatible row cross.key) tested

theorem step (lo : 400≤N) (hi : N<699) (g : Start N c L R F P T)
    (base : ∀ S∈F,(c:ℤ)∉S → initial N<S.card) (prev : Beyond N c a F)
    (rows : List Entry) (bounds : 1≤m ∧ m≤4 ∧ o≤600)
    (tab : bill m a j e=true) (tested : checks 1 (711/100) (605/100) m a o e 0 rows=true) : Beyond N c o F := by
  let h := max (initial N) (a*N/1000)
  have low : 35≤h := by unfold h initial; split <;> omega
  have large (S) (hs : S∈F) (miss : (c:ℤ)∉S) : h<S.card := by
    have := base _ hs miss
    have := prev _ hs miss
    unfold h
    omega
  have lbound : L≤680 := by
    have sub : P⊆Finset.Icc (L:ℤ) (N:ℤ) := fun x hx =>
      Finset.mem_Icc.mpr ⟨g.right_lower x hx,
        ((mem_ground _ _).mp (g.legal.1 P (Finset.mem_sdiff.mp g.right_member).1 hx)).2⟩
    have lim := Finset.card_le_card sub
    rw [Int.card_Icc] at lim
    have := large P (Finset.mem_sdiff.mp g.right_member).1 g.right_avoids
    omega
  exact advance (by omega) hi g (γ:=1) (α:=711/100) (β:=605/100)
    (by push_cast; linarith only [Dual1310Harmonic.bound 680 7110 lbound (by decide +kernel)])
    (by
      have hh := Dual1310Harmonic.bound 236 6050 (show (N-1)/3≤236 by omega) (by decide +kernel)
      push_cast
      linarith only [hh]) (by norm_num)
    (by simpa using (show (400:ℝ)≤N by exact_mod_cast lo)) (by omega : 25≤h)
    (by unfold h; omega) large (exceptions lo hi g base prev tab) rows bounds tested

end JSP233.GradeCycle
