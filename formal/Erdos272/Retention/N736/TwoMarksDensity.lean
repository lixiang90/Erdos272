module

public import Erdos272.Retention.N736.TwoMarksProfile
public import Erdos272.Counting.N736.TwoMarksMoment
public import Erdos272.Retention.N1050.CrowdedFee
public import Erdos272.Counting.N736.TwoMarksObstruction
public import Erdos272.Retention.N10000.SpacingDensity

@[expose] public section
namespace JSP233.TwoMarksDensity
open StarCompletion APGeometry APCount41 APPrepare49 DenseDeletion40 PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem price_mono {n s u : ℝ} (su : s ≤ u) (up : s+u+3 ≤ 2*n) :
    s*n-(s^2+3*s)/2 ≤ u*n-(u^2+3*u)/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr up)]

open RootModel291012 TwoMarksSquare

/-- For each absent residue constraint the missing steps are excluded
from the exterior. A present constraint gives a shifted endpoint count. -/
def Stage (m : ℕ) (y z e h : ℝ) : Prop :=
  (∃ x w v, Split y z 0 0 e h x w v) ∨
  (2≤m ∧ ∃ p, JointEven.Saving m p ∧
    (((∃ x w v, Split y z 0 1 e h x w v) ∧ (∃ w, TwoMarksSquare.Odd y z p 0 0 e h w)) ∨
     (3≤m ∧ ∃ i j, ReachExterior.Third m 0 i ∧ ReachExterior.Third m p j ∧ Wide y z p i j e h)))

def Fee (n l r c q y z t : ℝ) : Prop :=
  q+t*c*(n-r)/4≤(1+z-y)*l*(n-r)-c*(n-r)+ChainHead.left z*l+ChainHead.right z*(n-r)-c+2+excess y

set_option maxHeartbeats 2250000 in
theorem raise {N c L R m t : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {y z e h : ℝ}
    (lo : 736≤N) (hi : N<750) (g : Start N c L R F P T)
    (lt : L<R) (small : L≤680) (fitL : 1000*L<515*N) (room : 350≤N-c) (smallC : c≤380) (wide : 110≤R-c-1)
    (spec : FocalExterior.Spec m z) (steps : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S≤m)
    (less : ((Omitted N c F).card:ℝ)≤e*N)
    (short : TwoMarksMoment.Cut F c m y) (fit : Stage m y z e h) (u : t≤607)
    (budget : h < 736*((1/2-1/242)-(t:ℝ)/1000+((t:ℝ)/1000)^2/2)+3*t/2000) :
    ∀ S∈F,(c:ℤ)∉S → t*N<1000*S.card := by
  have nlo : (736:ℝ)≤N := by exact_mod_cast lo
  let q : ℝ := (Avoiders (F.filter IsAP) (c:ℤ)).card-edge z L ((N:ℝ)-R)
  have raw {p i : ℝ} (gap : p=0 ∨ (JointEven.Saving m p ∧ ¬ExclusiveExterior.EvenRoot F c))
      (alt : i=0 ∨ (ReachExterior.Third m p i ∧ ¬ReachHead.TripleRoot F c)) :
      Gate N L ((N:ℝ)-R) c z p i ((Omitted N c F).card+edge z L ((N:ℝ)-R)) := by
    rw [←boundary spec]
    simpa only [Width,ite_eq_left room,ite_eq_left smallC,ite_eq_right (show ¬(m=11 ∧ R-c-1<110) by omega),zero_mul,sub_zero] using
      (TwoMarksProfile.early lo (by omega) g gap alt spec steps (by omega) (VisibleProfile.harmonic (by omega))).2.2.2 lt small (by omega) (.inl room) (.inl wide)
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have fee {k j : ℕ} {r : ℝ} (k2 : k=0 ∨ k=c ∧ 2≤m ∧ ExclusiveExterior.EvenRoot F c)
      (j3 : j=0 ∨ j=c ∧ 3≤m ∧ ReachHead.TripleRoot F c)
      (eq : (k:ℝ)/4+(j:ℝ)/9=r*c/4) : Fee N L R c q y z r := by
    have f := TwoMarksMoment.actual_progressions m z spec g hi short (k:=k) (by have := g.root_left;omega)
      (by tauto) (by
        intro S hs ap miss d right
        rcases k2 with rfl|⟨eqc,_,even⟩
        · have := (mem_ground N _).mp (g.legal.1 S hs (low_spec (isAP_nonempty ap)).1)
          omega
        rw [eqc]
        exact ExclusiveExterior.aligned g.legal even hs ap d miss
          ((show (c:ℤ)≤R by exact_mod_cast g.root_left.le.trans g.left_right).trans right))
      (j:=j) (by have := g.root_left;omega) (by tauto) (by
        intro S hs ap miss d right
        rcases j3 with rfl|⟨eqc,_,third⟩
        · have := (mem_ground N _).mp (g.legal.1 S hs (low_spec (isAP_nonempty ap)).1)
          omega
        rw [eqc]
        exact ReachHead.aligned g.legal third hs ap d miss
          ((show (c:ℤ)≤R by exact_mod_cast g.root_left.le.trans g.left_right).trans right)) steps
    dsimp only [Fee,q,Width]
    rw [←boundary spec]
    linarith only [f,congrArg (fun u => u*((N:ℝ)-R)) eq]
  intro S hs miss
  by_contra! bad
  have sub : CommonKernel (Ground N) F (c:ℤ) ⊆ S := fun _ hx =>
    (Finset.mem_filter.mp hx).2 S (Finset.mem_filter.mpr ⟨hs,miss⟩)
  have ker : 1000*(CommonKernel (Ground N) F (c:ℤ)).card ≤ 607*N := by
    have := Finset.card_le_card sub
    have := Nat.mul_le_mul_right N u
    omega
  have obs := TwoMarksObstruction.actual lo (by omega) (by have := g.root_left; omega) ker g.root_mem g.legal g.near_card g.root
  have zero : (0:ℝ)*L ≤ c := by simp
  have full : (c:ℝ) ≤ 1*L := by simpa only [one_mul] using cl
  have bound : (1/2-1/242)*(N : ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c : ℤ)).card : ℝ)+h*N := by
    have split {i r : ℝ} (alt : i=0 ∨ (ReachExterior.Third m 0 i ∧ ¬ReachHead.TripleRoot F c))
        (paid : Fee N L R c q y z r) (ok : ∃ x w v, Split y z i r e h x w v) :
        (1/2-1/242)*(N:ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c:ℤ)).card:ℝ)+h*N := by
      obtain ⟨x,w,v,a,b⟩ := ok
      rcases le_total (c:ℝ) (x*L) with low|high
      · have cap := charge (q:=((Avoiders (F.filter IsAP) (c:ℤ)).card:ℝ)) nlo zero low (raw (.inl rfl) alt) less paid (by norm_num) (by norm_num) a
        have cost := obs.low
        unfold TwoMarksObstruction.Price at cost
        linarith only [cost,cap,less]
      have cap := charge (q:=((Avoiders (F.filter IsAP) (c:ℤ)).card:ℝ)) nlo high full (raw (.inl rfl) alt) less paid (by norm_num) (by norm_num) b
      have cost := obs.high
      unfold TwoMarksObstruction.Price at cost
      linarith only [cost,cap,less]
    have odd {p i r : ℝ} (no : ¬ExclusiveExterior.EvenRoot F c) (save : JointEven.Saving m p)
        (alt : i=0 ∨ (ReachExterior.Third m p i ∧ ¬ReachHead.TripleRoot F c))
        (paid : Fee N L R c q y z r) (ok : ∃ w, TwoMarksSquare.Odd y z p i r e h w) :
        (1/2-1/242)*(N:ℝ)^2 ≤ ((RootPart (CrookedMembers F) (c:ℤ)).card:ℝ)+h*N := by
      obtain ⟨w,a|b⟩ := ok
      · have cap := charge (q:=((Avoiders (F.filter IsAP) (c:ℤ)).card:ℝ)) nlo zero full (raw (.inr ⟨save,no⟩) alt) less paid (by norm_num) (by norm_num) a
        have cost := obs.odd no
        unfold TwoMarksObstruction.Price at cost
        linarith only [cost,cap,less]
      have cap := charge (q:=((Avoiders (F.filter IsAP) (c:ℤ)).card:ℝ)) nlo zero full (raw (.inr ⟨save,no⟩) alt) less paid (by norm_num) (by norm_num) b
      have cost := obs.narrow no
      unfold TwoMarksObstruction.Price at cost
      linarith only [cost,cap,less]
    rcases fit with unit|⟨m2,p,save,⟨a,b⟩|⟨m3,i,j,u,v,a,b,d,f⟩⟩
    · exact split (.inl rfl) (fee (.inl rfl) (.inl rfl) (by norm_num)) unit
    · by_cases ev : ExclusiveExterior.EvenRoot F c
      · exact split (.inl rfl) (fee (.inr ⟨rfl,m2,ev⟩) (.inl rfl) (by norm_num)) a
      exact odd ev save (.inl rfl) (fee (.inl rfl) (.inl rfl) (by norm_num)) b
    by_cases ev : ExclusiveExterior.EvenRoot F c
    · by_cases tr : ReachHead.TripleRoot F c
      · exact split (.inl rfl) (fee (.inr ⟨rfl,m2,ev⟩) (.inr ⟨rfl,m3,tr⟩) (by ring)) a
      exact split (.inr ⟨u,tr⟩) (fee (.inr ⟨rfl,m2,ev⟩) (.inl rfl) (by norm_num)) b
    by_cases tr : ReachHead.TripleRoot F c
    · exact odd ev save (.inl rfl) (fee (.inl rfl) (.inr ⟨rfl,m3,tr⟩) (by push_cast; ring)) d
    exact odd ev save (.inr ⟨v,tr⟩) (fee (.inl rfl) (.inl rfl) (by norm_num)) f
  have tn : (t:ℝ)≤607 := by exact_mod_cast u
  have tpos := Nat.cast_nonneg (α:=ℝ) t
  have nn := Nat.cast_nonneg (α:=ℝ) N
  let A := (1/2-1/242)-(t:ℝ)/1000+((t:ℝ)/1000)^2/2
  have pos : 0≤A := by dsimp [A]; linarith only [tn,sq_nonneg ((t:ℝ)/1000-607/1000)]
  have pay := mul_le_mul_of_nonneg_right nlo (mul_nonneg pos nn)
  have rate := mul_lt_mul_of_pos_right budget (show (0:ℝ)<N by linarith only [nlo])
  dsimp only [A] at pay
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have low : 1000*(S.card:ℝ)≤t*N := by exact_mod_cast bad
  have mono := price_mono (s:=(S.card:ℝ)) (u:=(t:ℝ)*N/1000) (n:=(N:ℝ))
    (by linarith only [low]) (by linarith only [low,nlo,mul_le_mul_of_nonneg_right tn nn])
  linarith only [bound,pay,rate,quad,mono,nlo,mul_nonneg tpos nn]

#print axioms raise
end
end JSP233.TwoMarksDensity
