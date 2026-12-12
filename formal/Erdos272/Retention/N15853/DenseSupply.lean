module

public import Erdos272.Retention.N20258.RootedSupply20258
public import Erdos272.Retention.N15853.DenseAxes

@[expose] public section
namespace JSP233.DenseSupplyProfile
open ShortSupplyProfile20258

noncomputable section
set_option autoImplicit false

/-- A square certificate for a quadratic with the mixed term `-k*L*b`. -/
private theorem quadratic_bound {L b k u v E : ℝ} (hD : 0 < 2*alpha-k^2)
    (hE : (u+k*v)^2+(2*alpha-k^2)*v^2 ≤ 2*(2*alpha-k^2)*E) :
    -E ≤ alpha*L^2-k*L*b+b^2/2-u*L-v*b := by
  have h : 0 ≤ 2*(2*alpha-k^2)*(alpha*L^2-k*L*b+b^2/2-u*L-v*b+E) := by
    calc
      0 ≤ ((2*alpha-k^2)*L-(u+k*v))^2 +
          (2*alpha-k^2)*(b-k*L-v)^2 +
          (2*(2*alpha-k^2)*E-((u+k*v)^2+(2*alpha-k^2)*v^2)) :=
        add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))) (sub_nonneg.mpr hE)
      _ = _ := by ring
  have hh := nonneg_of_mul_nonneg_right h (show 0 < 2*(2*alpha-k^2) by linarith only [hD])
  linarith only [hh]

structure Objective where
  a : ℝ
  cWeight : ℝ
  bWeight : ℝ
  target : ℝ
  multiplier : ℝ

private structure Estimate where
  start : ℝ
  rate : ℝ
  left : ℝ
  right : ℝ
  root : ℝ
  offset : ℝ

private def Estimate.value (e : Estimate) (L b c : ℝ) :=
  alpha*L^2-kappa*c*b+b^2/2-e.left*L-e.right*b+e.root*c

private def Estimate.margin (e : Estimate) (o : Objective) :=
  (o.multiplier*o.target-e.rate)*e.start-e.offset

private def Estimate.valid (e : Estimate) (o : Objective) : Prop :=
  let v := e.right+o.multiplier*o.bWeight
  0 < o.multiplier ∧ 0 ≤ o.multiplier*o.target-e.rate ∧
  (e.left+o.multiplier*o.a)^2+(2*alpha)*v^2 ≤ 2*(2*alpha)*e.margin o ∧
  (e.left-e.root+o.multiplier*(o.a+o.cWeight)+kappa*v)^2+
    (2*alpha-kappa^2)*v^2 ≤ 2*(2*alpha-kappa^2)*e.margin o

private theorem linear_bound (e : Estimate) (o : Objective) (ho : e.valid o) {N L b c : ℝ}
    (hn : e.start ≤ N) (hc : 0 ≤ c) (hcL : c ≤ L) (hp : e.value L b c ≤ e.rate*N+e.offset) :
    o.a*L+o.cWeight*c+o.bWeight*b ≤ o.target*N := by
  obtain ⟨hl,hs,h0,h1⟩ := ho
  have z := quadratic_bound (L := L) (b := b) (k := 0) (u := e.left+o.multiplier*o.a)
    (v := e.right+o.multiplier*o.bWeight) (E := e.margin o)
    (by norm_num [alpha]) (by simpa using h0)
  have endp := quadratic_bound (L := L) (b := b) (k := kappa)
    (u := e.left-e.root+o.multiplier*(o.a+o.cWeight))
    (v := e.right+o.multiplier*o.bWeight) (E := e.margin o) (by norm_num [alpha,kappa]) h1
  have lower : -(e.margin o) ≤ e.value L b c-o.multiplier*(o.a*L+o.cWeight*c+o.bWeight*b) := by
    unfold Estimate.value
    by_cases h : 0 ≤ e.root-kappa*b-o.multiplier*o.cWeight
    · nlinarith only [z,mul_nonneg hc h]
    · nlinarith only [endp,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcL) (le_of_not_ge h)]
  apply (le_of_mul_le_mul_left _ hl)
  have ht := mul_nonneg hs (sub_nonneg.mpr hn)
  unfold Estimate.margin at lower
  nlinarith only [hp,lower,ht]

private def prefixLow : Objective := ⟨2002,-1810,1193,19159/105,9/50⟩
private def prefixMid : Objective := ⟨30,-26,19,3,11⟩
private def prefixHigh : Objective := ⟨12,-11,4,1,29⟩
private def longLow : Objective := ⟨1001,192,192,39319/210,227/1000⟩
private def longMid : Objective := ⟨15,4,4,7/2,9⟩
private def longHigh : Objective := ⟨6,-2,1,1,35⟩
private def wide : Objective := ⟨2,-1,1,1,54⟩

private def objectives := [prefixLow,prefixMid,prefixHigh,longLow,longMid,longHigh,wide]

private theorem of_estimate (e : Estimate) {N c L b : ℕ} (hn : e.start ≤ N) (hc : c ≤ L)
    (hp : e.value L b c ≤ e.rate*N+e.offset) (checked : ∀ o ∈ objectives, e.valid o) :
    Gates N c L b := by
  have bound (o : Objective) (h : o ∈ objectives) := linear_bound e o (checked o h)
    hn (Nat.cast_nonneg c)
    (show (c : ℝ) ≤ L by exact_mod_cast hc) hp
  constructor
  · have h := bound prefixLow (by simp [objectives])
    dsimp only [prefixLow] at h
    exact_mod_cast (show (105 : ℝ)*(2002*L+1193*b) ≤ 19159*N+105*1810*c by linarith only [h])
  · have h := bound prefixMid (by simp [objectives])
    dsimp only [prefixMid] at h
    exact_mod_cast (show (30 : ℝ)*L+19*b ≤ 3*N+26*c by linarith only [h])
  · have h := bound prefixHigh (by simp [objectives])
    dsimp only [prefixHigh] at h
    exact_mod_cast (show (12 : ℝ)*L+4*b ≤ N+11*c by linarith only [h])
  · have h := bound longLow (by simp [objectives])
    dsimp only [longLow] at h
    exact_mod_cast (show (210 : ℝ)*(1001*L+192*c+192*b) ≤ 39319*N by linarith only [h])
  · have h := bound longMid (by simp [objectives])
    dsimp only [longMid] at h
    exact_mod_cast (show (2 : ℝ)*(15*L+4*c+4*b) ≤ 7*N by linarith only [h])
  · have h := bound longHigh (by simp [objectives])
    dsimp only [longHigh] at h
    exact_mod_cast (show (6 : ℝ)*L+b ≤ N+2*c by linarith only [h])
  · have h := bound wide (by simp [objectives])
    dsimp only [wide] at h
    exact_mod_cast (show (2 : ℝ)*L+b ≤ N+c by linarith only [h])

private def budget : Estimate := ⟨15853,16,62,15,0,872⟩

theorem of_early {N c L b : ℕ} (hn : 15853 ≤ N) (hc : c ≤ L)
    (hp : alpha*(L : ℝ)^2-kappa*c*b+(b : ℝ)^2/2 ≤ 16*N+62*L+15*b+872) :
    Gates N c L b := by
  apply of_estimate budget (by dsimp [budget]; exact_mod_cast hn) hc
  · dsimp only [budget,Estimate.value]
    linarith only [hp]
  · intro o ho
    simp only [objectives,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [Estimate.valid,Estimate.margin,budget,prefixLow,prefixMid,prefixHigh,
        longLow,longMid,longHigh,wide,alpha,kappa]

end
end JSP233.DenseSupplyProfile

namespace JSP233.DenseRootSupply
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem actual_gates {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 15853 ≤ N) (hi : N < 19227) (g : Start N c L R F P T)
    (left : 6*L < N) (count : (Omitted N c F).card+1 ≤ L+(N-R))
    (unit : ∀ S ∈ F, IsAP S → (c : ℤ) ∉ S → Step S=1) :
    ShortSupplyProfile20258.Gates N c L (N-R) := by
  let G := GenericRecovery291012.Readded N 12 F (c : ℤ)
  have sub : G ⊆ F := Finset.sdiff_subset
  have legal : Legal (Ground N) G :=
    ⟨fun S hS => g.legal.1 S (sub hS),fun S hS T hT => g.legal.2 S (sub hS) T (sub hT)⟩
  have small := ActualPreparation208.actual_small_AP_cut_count (by omega : 19 ≤ N) legal
  have smallR : ((SmallAP G).card : ℝ) ≤ 2*N+0 := by
    exact_mod_cast (show (SmallAP G).card ≤ 2*N+0 by omega)
  have ex := RootedExterior20258.actual (L := L) g.right_ground legal (fun S hS => unit S (sub hS))
  let b : ℝ := (N : ℝ)-R
  let adj := (129/200 : ℝ)*((c : ℝ)-L)*b
  have cL : (c : ℝ) ≤ L := by exact_mod_cast g.root_left.le
  have adjBound : ((EX (PreparedAP G c L) R).card : ℝ) ≤
      (129/200 : ℝ)*L*((N : ℝ)-R)+Width N L R*Harmonic N+N-
      0*N-0*Width N L R+adj := by
    dsimp only [Width,adj,b]
    have harm := mul_le_mul_of_nonneg_right cL (harmonic_nonneg N)
    linarith only [ex,harm]
  have raw := RawProfile67702.actual_raw_with_bounds g (by omega : 19 ≤ N)
    (by omega : N ≤ 720896) smallR adjBound
  have rn : (R : ℝ) ≤ N := by exact_mod_cast g.right_ground
  have hn : Harmonic N ≤ 1103/100 :=
    (HarmonicSharp39.actual_harmonic_tight N 15 (by omega)).trans (by norm_num)
  have nterm := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) N)
  have wterm := mul_le_mul_of_nonneg_left hn
    (add_nonneg (Nat.cast_nonneg (α := ℝ) L) (sub_nonneg.mpr rn))
  have cl := g.root_left
  have coef : DyadicWidth20258.coefficient L ≤ 461/10 :=
    (DenseAxes.coefficient_at (by omega : 1≤L) (show L<2^12 by omega)).trans (by norm_num)
  have lterm := mul_le_mul_of_nonneg_left coef
    (Nat.cast_nonneg (α := ℝ) L)
  have e : ((Omitted N c F).card : ℝ)+1 ≤ L+((N : ℝ)-R) := by
    have h : ((Omitted N c F).card : ℝ)+1 ≤ (L : ℝ)+(N-R : ℕ) := by exact_mod_cast count
    simpa only [Nat.cast_sub g.right_ground] using h
  apply DenseSupplyProfile.of_early lo cl.le
  rw [Nat.cast_sub g.right_ground]
  dsimp only [ShortSupplyProfile20258.alpha,ShortSupplyProfile20258.kappa]
  dsimp only [Recovery208.WidthProfile,MiddleCost,CovarianceScalar213.Polynomial,
    GeometryCost,Width,adj,b] at raw
  unfold DyadicWidth20258.coefficient at lterm
  linarith only [raw,nterm,wterm,lterm,e,rn,Nat.cast_nonneg (α := ℝ) N,
    Nat.cast_nonneg (α := ℝ) L,Nat.cast_nonneg (α := ℝ) c]

#print axioms actual_gates
end
end JSP233.DenseRootSupply
