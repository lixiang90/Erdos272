module

public import Erdos272.Graded.N400.GradeEscape
public import Erdos272.Graded.N400.GradeSeed
import all Erdos272.Graded.N400.GradeEscape
import all Erdos272.Graded.N400.GradeSeed
import all Erdos272.Graded.N400.GradeDense

@[expose] public section
namespace JSP233.GradeFresh
open StarCompletion StarResources30 PrivatePairExistence IntrinsicTriples208
open GradeEscape SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

def target (n : ℝ) := n*(n-275)/100

/-- Keep the n-dependent gain when replacing n by 300 in the
coefficient of the squared complement. The bill decreases up to s. -/
private theorem scale {n t s y : ℝ} (lo : 300≤n) (le : t≤s) (pos : 0≤t)
    (short : 100*s≤58*n) (pay : bill n t y (5600/1000)) :
    20.68*(n-s)^2-2.74*n^2+0.2*n*s ≤ n*(y-target n) := by
  have nn : 0≤n := by linarith only [lo]
  have change := mul_nonneg (sub_nonneg.mpr le)
    (show 0≤8*(2*n-t-s)-24 by linarith only [short,le,lo])
  have minSq := pow_le_pow_left₀ (show 0≤0.42*n by positivity)
    (show 0.42*n≤n-s by linarith only [short]) 2
  have gain : 0≤8*(n-s)^2-(16/66+116/100)*n^2 := by
    linarith only [minSq,sq_nonneg n]
  unfold bill at pay
  unfold target
  linarith only [mul_le_mul_of_nonneg_left pay nn,mul_nonneg nn change,
    mul_nonneg (sub_nonneg.mpr lo) gain,mul_le_mul_of_nonneg_right lo nn,
    mul_nonneg nn (pos.trans le),sq_nonneg (n-s),sq_nonneg n]

/-- Subtract the chord on [1/5,27/50]. The remainder is the product
of the two endpoint distances and a nonnegative quadratic. -/
private theorem product {n s : ℝ} (lo : 300≤n) (left : n≤5*s) (right : 100*s≤54*n) :
    n^4/3 < (20.68*(n-s)^2-3.04*n^2)*((14/15*s)^2) := by
  have np : 0<n := by linarith
  have sp : 0≤s := by linarith
  have a : 0≤s-0.2*n := by linarith
  have b : 0≤0.54*n-s := by linarith
  have q : 0≤ -20.68*s^2+26.0568*n*s+3.875472*n^2 := by
    linarith only [mul_nonneg sp (show 0≤26.0568*n-20.68*s by linarith),sq_nonneg n]
  linarith only [mul_nonneg (mul_nonneg a b) q,mul_nonneg b (pow_nonneg np.le 3),pow_pos np 4]

/-- Every prefix is charged only for its unused private triples.
The complementary tail pays at the threshold s, with one correction
for the exceptional progressions in GradeRare. -/
def crooked (F : Finset (Finset ℤ)) (c : ℤ) :=
  (Avoiders F c).filter fun S => ¬IsAP S

def early (F : Finset (Finset ℤ)) (c : ℤ) (s : ℕ) :=
  (crooked F c).filter fun S => S.card<s

def outside (F : Finset (Finset ℤ)) (c : ℤ) (s : ℕ) :=
  F \ (crooked F c \ early F c s)

def used (E : Finset (Finset ℤ)) := ∑ S∈E,(Pool S).card

theorem balance {s : ℕ} (hi : N≤698) (law : Legal (Ground N) F) (big : 36≤s) :
    100*((crooked F c).card:ℝ)*((s:ℝ)-4)^2 + 200*used (outside F c s) ≤
      200*(used F:ℝ)+GradeRare.limit N s*(41*(s:ℝ)^2-200*s+1600)
        +100*(early F c s).card*((s:ℝ)-4)^2 := by
  let E := crooked F c
  let P := early F c s
  let D := E \ P
  have sub : P⊆E := Finset.filter_subset _ _
  have inc : E⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have leg : Legal (Ground N) E := ⟨fun S hs => law.1 S (inc hs),
    fun S hs T ht => law.2 S (inc hs) T (inc ht)⟩
  have cost := GradeSeed.mass (E:=D) hi
    ⟨fun S hs => leg.1 S (Finset.mem_sdiff.mp hs).1,
     fun S hs T ht => leg.2 S (Finset.mem_sdiff.mp hs).1 T (Finset.mem_sdiff.mp ht).1⟩
    (fun S hs => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2) big le_rfl
    (fun S hs => le_of_not_gt (fun lt => (Finset.mem_sdiff.mp hs).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hs).1,lt⟩)))
  have ds : D⊆F := Finset.sdiff_subset.trans inc
  have total : (used (F \ D):ℝ)+used D=used F := by
    exact_mod_cast (show used (F \ D)+used D=used F from Finset.sum_sdiff ds)
  change 100*(D.card:ℝ)*((s:ℝ)-4)^2 ≤ 200*used D+_ at cost
  rw [←show D.card+P.card=(crooked F c).card from Finset.card_sdiff_add_card_eq_card sub,
    Nat.cast_add]
  change 100*((D.card:ℝ)+P.card)*((s:ℝ)-4)^2 + 200*used (F \ D) ≤ _ + 100*P.card*((s:ℝ)-4)^2
  linarith only [cost,total]

/-- Convert the correction to a fraction of one linear term. -/
theorem correction {s : ℕ} (N : ℕ) (big : 36≤s) :
    (GradeRare.limit N s:ℝ)*(41*(s:ℝ)^2-200*s+1600) ≤
      33*N*((s:ℝ)-4)^2 := by
  have div : (N-1)/(s-2)≤(N-1)/34 := Nat.div_le_div_left (by omega) (by decide)
  have bound : 100*GradeRare.limit N s≤69*N := by unfold GradeRare.limit; omega
  have hr : (36:ℝ)≤s := by exact_mod_cast big
  have cost : 41*(s:ℝ)^2-200*s+1600 ≤ 47*((s:ℝ)-4)^2 := by
    linarith only [sq_nonneg ((s:ℝ)-36),hr]
  linarith only [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) (GradeRare.limit N s)),
    mul_le_mul_of_nonneg_right (show 100*(GradeRare.limit N s:ℝ)≤69*N by exact_mod_cast bound)
      (sq_nonneg ((s:ℝ)-4)),mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg ((s:ℝ)-4))]

/-- No loss of paid triples in the prefix when the kernel is small. -/
private theorem saved {s : ℕ} (lo : 300≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (left : N≤5*s) (right : 100*s≤54*N) {y : ℝ}
    (tiny : y≤(crooked F c).card+(escapes F c).card+(1:ℝ))
    (floor : 20.68*((N:ℝ)-s)^2-2.74*(N:ℝ)^2+0.2*N*s≤N*(y-target N)) :
    target N*((s:ℝ)-4)^2 + 2*used (outside F c s) <
      ((escapes F c).card+(early F c s).card:ℝ)*((s:ℝ)-4)^2 := by
  have hn : (300:ℝ)≤N := by exact_mod_cast lo
  have hs : (60:ℝ)≤s := by exact_mod_cast (show 60≤s by omega)
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have sp := Nat.cast_nonneg (α:=ℝ) s
  have core := pow_le_pow_left₀ (show (0:ℝ)≤14/15*s by positivity)
    (show 14/15*(s:ℝ)≤s-4 by linarith only [hs]) 2
  have full := product (s:=s) hn (by exact_mod_cast left) (by exact_mod_cast right)
  have pos : 0≤20.68*((N:ℝ)-s)^2-3.04*(N:ℝ)^2 := by
    have r : 100*(s:ℝ)≤54*N := by exact_mod_cast right
    linarith only [pow_le_pow_left₀ (show (0:ℝ)≤0.46*N by positivity)
      (show 0.46*(N:ℝ)≤N-s by linarith only [r]) 2,sq_nonneg (N:ℝ)]
  have ls : (N:ℝ)≤5*s := by exact_mod_cast left
  have gt := mul_le_mul_of_nonneg_left ls nn
  have good : (N:ℝ)^4/3 < N*(y-target N-0.34*N)*((s:ℝ)-4)^2 := by
    apply full.trans_le
    exact mul_le_mul (by linarith only [floor,gt,mul_nonneg nn sp]) core
      (by positivity) (by linarith only [floor,gt,mul_nonneg nn sp,pos])
  have pay := balance (c:=c) (s:=s) (by omega) law (by omega)
  have cap := actual_capacity law
  rw [ground_card] at cap
  have total : (used F:ℝ)≤N.choose 3 := by exact_mod_cast cap
  rw [APResidual208.cast_choose_three] at total
  by_contra! no
  have bound : 3*(y-target N-0.34*N)*((s:ℝ)-4)^2 ≤ (N:ℝ)^3 := by
    linarith only [pay,total,correction N (show 36≤s by omega),no,
      mul_le_mul_of_nonneg_right tiny (sq_nonneg ((s:ℝ)-4)),
      mul_nonneg (show 0≤(N:ℝ)-100 by linarith only [hn]) (sq_nonneg ((s:ℝ)-4)),
      mul_le_mul_of_nonneg_right hn nn,nn]
  linarith only [good,mul_le_mul_of_nonneg_left bound nn]

/-- Above 54 percent the long cores share a pair. A cubic bound
on the other cores leaves room for a one-point kernel. -/
private theorem high {E : Finset (Finset ℤ)} (lo : 300≤N) (hi : N≤399)
    (leg : Legal (Ground N) E) (bad : ∀ S∈E, ¬IsAP S)
    (long : ∀ S∈E, 54*N≤100*S.card) : E.card+1≤N := by
  let k := (201*N+399)/400
  let J := E.filter fun S => k≤MaxAPSize S
  have sub : J⊆E := Finset.filter_subset _ _
  have part : J.card+(E.filter fun S => ¬k≤MaxAPSize S).card=E.card :=
    Finset.card_filter_add_card_filter_not _
  have low := GradeDense.flexible (q:=300) (l:=2/10) (t:=54/100) (p:=24/100)
    (x:=65/100) (v:=26/100) (by omega) (by omega) (by exact_mod_cast lo) (by norm_num)
    leg (fun S hs => by linarith only [show 54*(N:ℝ)≤100*S.card by exact_mod_cast long S hs])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have cap : 100*(E.filter fun S => ¬k≤MaxAPSize S).card≤26*N+200 := by
    exact_mod_cast (show 100*((E.filter fun S => ¬k≤MaxAPSize S).card:ℝ)≤26*N+200 by
      unfold k; linarith only [low])
  by_cases ne : J.Nonempty
  · obtain ⟨T,ht⟩ := ne
    have big := GradeDense.exterior (J:=J) (Ω:=Ground N) (u:=(N:ℤ)/2)
      ⟨fun S hs => leg.1 S (sub hs),fun S hs U hu => leg.2 S (sub hs) U (sub hu)⟩
      (fun S hs => bad S (sub hs)) (fun S hs => by
        have := (Finset.mem_filter.mp hs).2
        exact GradeDense.middle (by omega) (leg.1 S (sub hs)) (by unfold k at this; omega)) ht
    rw [ground_card] at big
    have := long T (sub ht)
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty] at part
  omega

/-- In a counterexample, the short crooked members and avoiding APs
must jointly exceed the target. Unless APs alone suffice, all triples
outside the long crooked tail are charged against the same prefix. -/
theorem weighted {v : ℕ} (lo : 300≤N) (hi : N≤399) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (counter : B N<F.card) (left : N≤5*v) (right : 100*v≤54*N)
    (few : (escapes F c).card≤target N) :
    target N*((v:ℝ)-4)^2 + 2*used (outside F c v) <
      ((escapes F c).card+(early F c v).card:ℝ)*((v:ℝ)-4)^2 := by
  let E := crooked F c
  let J := (escapes F c).card
  let K := (CommonKernel (Ground N) F c).card
  let y := (Avoiders F c).card+(K:ℝ)
  have part : J+E.card=(Avoiders F c).card := Finset.card_filter_add_card_filter_not _
  have eq : y=(E.card:ℝ)+J+K := by
    unfold y
    rw [←part,Nat.cast_add,add_comm (J:ℝ)]
  change (J:ℝ)≤target N at few
  have inc : E⊆Avoiders F c := Finset.filter_subset _ _
  have sub := inc.trans (Finset.filter_subset _ _)
  have leg : Legal (Ground N) E := ⟨fun S hs => law.1 S (sub hs),
    fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
  have bad (S) (hs : S∈E) : ¬IsAP S := (Finset.mem_filter.mp hs).2
  obtain ⟨S,hs,below⟩ := GradeDense.short58 (by omega) hi hc law counter
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image (Avoiders F c) Finset.card ⟨S,hs⟩
  have order := least S hs
  have floor : bill N T.card y (5600/1000) := pressure (by omega) (by omega) hc law counter ht
    (by omega) (Dual1310Harmonic.bound 142 5600 (show (N-1)/3≤142 by omega) (by decide +kernel))
  have hn : (300:ℝ)≤N := by exact_mod_cast lo
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have more : N<E.card+K := by
    have r : 100*(T.card:ℝ)≤58*N := by exact_mod_cast (show 100*T.card≤58*N by omega)
    have data := scale (s:=0.58*N) hn (by linarith only [r]) (Nat.cast_nonneg _) (by linarith) floor
    by_contra! no
    have bound : y-target N≤N := by
      linarith only [few,eq,show (E.card:ℝ)+K≤N by exact_mod_cast no]
    linarith only [data,mul_le_mul_of_nonneg_left bound nn,
      pow_pos (show (0:ℝ)<N by linarith only [hn]) 2]
  have tiny : K≤1 := (GradeEscape.kernel leg bad inc ht (by omega)).resolve_left more.not_ge
  have short : 100*T.card<54*N := by
    by_contra! long
    have := high lo hi leg bad (fun U hu => long.trans (Nat.mul_le_mul_left 100 (least U (inc hu))))
    omega
  let s := max v T.card
  have le : T.card≤s := le_max_right _ _
  have lr : N≤5*s := by unfold s; omega
  have rr : 100*s≤54*N := by unfold s; omega
  have data := scale (s:=s) hn (by exact_mod_cast le) (Nat.cast_nonneg _)
    (by exact_mod_cast (show 100*s≤58*N by omega)) floor
  have small : y≤(E.card:ℝ)+J+1 := by
    linarith only [eq,show (K:ℝ)≤1 by exact_mod_cast tiny]
  have out := saved (c:=c) lo hi law lr rr small data
  have same : s=v := by
    by_contra h
    have zero : early F c s=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro U hu
      obtain ⟨mem,sm⟩ := Finset.mem_filter.mp hu
      have := least U (inc mem)
      unfold s at *
      omega
    rw [zero,Finset.card_empty,Nat.cast_zero,add_zero] at out
    have pos := Nat.cast_nonneg (α:=ℝ) (used (outside F c s))
    exact out.not_ge (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right few (sq_nonneg _)) (by positivity))
  rwa [same] at out

theorem count {v : ℕ} (lo : 300≤N) (hi : N≤399) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (counter : B N<F.card) (left : N≤5*v) (right : 100*v≤54*N) :
    N*(N-275)<100*((escapes F c).card+(early F c v).card) := by
  have strict : target N<((escapes F c).card:ℝ)+(early F c v).card := by
    by_contra! no
    have few := (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) (early F c v).card)).trans no
    have out := weighted lo hi hc law counter left right few
    exact out.not_ge (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right no (sq_nonneg _)) (by positivity))
  unfold target at strict
  have lt : (N:ℝ)*((N:ℝ)-275)<100*((escapes F c).card+(early F c v).card:ℝ) :=
    by linarith only [strict]
  have sub : ((N-275:ℕ):ℝ)=(N:ℝ)-275 := by rw [Nat.cast_sub (by omega : 275≤N),Nat.cast_ofNat]
  rw [←sub] at lt
  exact_mod_cast lt

end
end JSP233.GradeFresh
