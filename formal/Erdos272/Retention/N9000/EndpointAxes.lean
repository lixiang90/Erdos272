module

public import Erdos272.Retention.N9000.EndpointDensity
public import Erdos272.Counting.N9000.EndpointKernel

@[expose] public section
namespace JSP233.EndpointAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤9000*a*t ∧ 0≤9000*a*t^2-b*t-r ∧ d<9000*(9000*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 9000≤n) (hu : 0≤u)
    (p : a*u^2≤b*u+r*n+d) (ok : Test a b r d t) : u<t*n := by
  obtain ⟨ha,ht,slope,pos,limit⟩ := ok
  have hn : 0≤n := by linarith only [lo]
  have rate : 0≤a*(u+t*n)-b := by
    nlinarith only [slope,mul_nonneg ha hu,mul_le_mul_of_nonneg_right lo (mul_nonneg ha ht)]
  by_contra! h
  have q := mul_nonneg (sub_nonneg.mpr h) rate
  have v := mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg (mul_nonneg ha (sq_nonneg t)) hn)
  nlinarith only [q,v,mul_nonneg (sub_nonneg.mpr lo) pos,limit,p]

def Check (r x y a b : ℝ) : Prop :=
  Test (3359/40000) (x+(329/200)*y) r (882+y^2/2) a ∧
  Test (2921/100000) (y+(329/200)*x/(114959/40000)) r (882+x^2/(114959/20000)) b

theorem project {n l w r x y : ℝ} (lo : 9000≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+882)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

private theorem few {N : ℕ} {F A : Finset (Finset ℤ)} (lo : 9000≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, 22*N<50*S.card) : (A.card:ℝ)≤(69/20)*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2*484/10000)≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2*484/10000)=∑ _S∈A,(N:ℝ)^2*484/10000 by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := (large S hs).le
    have nr : 22*(N:ℝ)≤50*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤22*N) nr 2
    apply le_trans _ (RootAvoiderCount20258.pool_quarter (by omega : N≤2^18)
      (legal.1 S (sub hs)) (bad S hs) (by omega))
    nlinarith only [sq]
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rw [APResidual208.cast_choose_three] at mass
  have cube := mul_le_mul_of_nonneg_right pos (sq_nonneg (N:ℝ))
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
  change (A.card:ℝ)*_≤_
  nlinarith only [mass,cube,pos]

/-- Obtain a first triple count at density 11/25, force unit steps, then
use the common central interval at density 61/100 for the last projection. -/
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 9000 ≤ N) (hi : N < 10000) (g : Start N c L R F P T) :
    L<2^11 ∧ (L:ℝ)≤79*N/500 ∧ Width N L R≤133*(N:ℝ)/500 ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 633*N < 1000*S.card := by
  have nlo : (9000:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (23/2+r)*N+(k+1/2)*L+(181/25)*Width N L R+882 := by
    have raw := SpacingProfile.profile (u:=L) (by omega) (by omega) g le_rfl (.inl rfl) k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have om := RootAvoiderCount20258.actual_omitted (by omega : 9000≤N) (by omega : N<2^16)
    g.root_mem g.legal g.near_card g.root
  have raw := cost 57 8 c14 (by unfold Omitted; exact_mod_cast om)
  have first := project nlo (Nat.cast_nonneg _) hw raw (43/200) (181/500) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤181*N/500 := by
    unfold Width at first
    linarith only [first.2]
  have large := EndpointDensity.initial lo (by omega) g (by linarith only [first.1]) w
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have bad : ∀ S∈Omitted N c F, ¬IsAP S :=
    fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have less := few lo (by omega) g.legal sub bad
    (fun S hs => (large S (sub hs) (Finset.mem_filter.mp hs).2).1)
  have mid := project nlo (Nat.cast_nonneg _) hw (cost 57 (69/20) c14 less)
    (39/200) (33/100) (by norm_num [Check,Test])
  have size : 200*L<39*N := by exact_mod_cast (show 200*(L:ℝ)<39*N by linarith only [mid.1])
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos (show L < 2^11 by omega)).trans (by norm_num)
  have base := cost (207/5) (69/20) c11 less
  have last := project nlo (Nat.cast_nonneg _) hw base (183/1000) (31/100) (by norm_num [Check,Test])
  have tight : (L:ℝ)≤183*N/1000 := by linarith only [last.1]
  have unit := SourceDensity.unit g (fun S hs miss => (large S hs miss).2 tight)
  have sharpen (r a b : ℝ) (small : ((Omitted N c F).card:ℝ)≤r*N)
      (check : Check (23/2+r) (55/2) (181/25) a b) (al : 3/20≤a) (bl : 1/4≤b) :
      (L:ℝ)≤a*N ∧ Width N L R≤b*N := by
    by_cases edge : 10≤(N:ℝ)-R
    · have raw := SpacingProfile.profile (u:=c) (by omega) (by omega) g g.root_left.le (.inr ⟨rfl,unit⟩) _ c11
      have save := mul_nonpos_of_nonneg_of_nonpos
        (show 0≤(129/200)*((N:ℝ)-R)+8-72/5 by linarith only [edge])
        (sub_nonpos.mpr (show (c:ℝ)≤L by exact_mod_cast g.root_left.le))
      have bound : (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
          (23/2+r)*N+(55/2)*L+(181/25)*Width N L R+882 := by
        linarith only [raw,save,small]
      have ax := project nlo (Nat.cast_nonneg _) hw bound a b check
      exact ⟨ax.1.le,ax.2.le⟩
    · have span : Width N L R≤(L:ℝ)+10 := by unfold Width; linarith only [edge]
      refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right al (Nat.cast_nonneg _)),
        le_trans ?_ (mul_le_mul_of_nonneg_right bl (Nat.cast_nonneg _))⟩
      · have hL := Nat.cast_nonneg (α:=ℝ) L
        have prod := mul_le_mul_of_nonneg_left span hL
        have sq := pow_le_pow_left₀ hL (show (L:ℝ)≤Width N L R from
          le_add_of_nonneg_right (sub_nonneg.mpr (by exact_mod_cast g.right_ground))) 2
        by_contra! h
        have high := mul_le_mul_of_nonneg_right h.le hL
        have rate := mul_le_mul_of_nonneg_right nlo hL
        nlinarith only [high,rate,prod,sq,h,nlo,span,base]
      · linarith only [tight,span,nlo]
  have narrow := sharpen (69/20) (17/100) (29/100) less (by norm_num [Check,Test]) (by norm_num) (by norm_num)
  have density := EndpointDensity.actual_density lo (by omega) g (by linarith only [narrow.1])
    (by unfold Width at narrow; linarith only [narrow.2]) unit
  have law : Legal (Ground N) (Omitted N c F) := ⟨fun S hs => g.legal.1 S (sub hs),
    fun S hs T ht => g.legal.2 S (sub hs) T (sub ht)⟩
  have count := EndpointWindow.dense_crooked lo (by omega) law bad
    (fun S hs => (density S (sub hs) (Finset.mem_filter.mp hs).2).1)
  have e : 6*((Omitted N c F).card:ℝ)≤5*N := by exact_mod_cast (show 6*(Omitted N c F).card≤5*N by omega)
  have sharp := sharpen (21/25) (79/500) (133/500) (by linarith only [e,nlo])
    (by norm_num [Check,Test]) (by norm_num) (by norm_num)
  have left : (L:ℝ)≤79*N/500 := by linarith only [sharp.1]
  have span : Width N L R≤133*(N:ℝ)/500 := by linarith only [sharp.2]
  exact ⟨by omega,left,span,unit,fun S hs miss => (density S hs miss).2 left span⟩

#print axioms actual
end
end JSP233.EndpointAxes
