module

public import Erdos272.Retention.N11000.SourceDensity
public import Erdos272.Retention.N12000.PowerProfile

@[expose] public section
namespace JSP233.SourceAxes
open StarCompletion APGeometry APCount41 DenseDeletion40 RootModel291012 DenseAxes DyadicWidth20258
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- One scalar check for either projection of the quadratic. -/
def Test (a b r d t : ℝ) : Prop :=
  0≤a ∧ 0≤t ∧ b≤11000*a*t ∧ 0≤11000*a*t^2-b*t-r ∧ d<11000*(11000*a*t^2-b*t-r)

private theorem below {n u a b r d t : ℝ} (lo : 11000≤n) (hu : 0≤u)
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
  Test (3359/40000) (x+(329/200)*y) r (873+y^2/2) a ∧
  Test (2921/100000) (y+(329/200)*x/(114959/40000)) r (873+x^2/(114959/20000)) b

theorem project {n l w r x y : ℝ} (lo : 11000≤n) (hl : 0≤l) (hw : 0≤w)
    (p : (114959/80000)*l^2-(329/200)*l*w+w^2/2≤r*n+x*l+y*w+873)
    (a b : ℝ) (ok : Check r x y a b) : l<a*n ∧ w<b*n := by
  constructor
  · apply below lo hl _ ok.1
    nlinarith only [p,sq_nonneg (w-(329/200)*l-y)]
  · apply below lo hw _ ok.2
    nlinarith only [p,sq_nonneg ((114959/40000)*l-(329/200)*w-x),sq_nonneg w]

private theorem few {N : ℕ} {F A : Finset (Finset ℤ)} (lo : 11000≤N) (hi : N<2^16)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, N<2*S.card) : (A.card:ℝ)≤(27/10)*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2/16)≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2/16)=∑ _S∈A,(N:ℝ)^2/16 by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big : N≤2*S.card := (large S hs).le
    have nr : (N:ℝ)≤2*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) nr 2
    apply le_trans _ (RootAvoiderCount20258.pool_quarter (by omega : N≤2^18)
      (legal.1 S (sub hs)) (bad S hs) (by omega))
    nlinarith only [sq]
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rw [APResidual208.cast_choose_three] at mass
  have cube := mul_le_mul_of_nonneg_right pos (sq_nonneg (N:ℝ))
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
  change (A.card:ℝ)*_≤_
  nlinarith only [mass,cube,pos]

/-- Project once with the crude omitted count. Half-sized avoiders reduce
that count by private triples, allowing a smaller logarithmic coefficient. -/
theorem actual {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 11000 ≤ N) (hi : N < 12000) (g : Start N c L R F P T) :
    L<2^11 ∧ Width N L R<27*(N:ℝ)/100 ∧
    (∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) ∧
    ∀ S ∈ F, (c:ℤ)∉S → 127*N < 200*S.card := by
  have nlo : (11000:ℝ)≤N := by exact_mod_cast lo
  have hw : 0≤Width N L R := add_nonneg (Nat.cast_nonneg L)
    (sub_nonneg.mpr (by exact_mod_cast g.right_ground))
  have pos : 1≤L := by have := g.root_left; omega
  have cost (k r : ℝ) (hc : coefficient L ≤ k) (om : ((Omitted N c F).card:ℝ)≤r*N) :
      (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
        (23/2+r)*N+(k+1/2)*L+(181/25)*Width N L R+873 := by
    have raw := PowerProfile.profile (u:=L) lo (by omega) g le_rfl (.inl rfl) k hc
    linarith only [raw,om,Nat.cast_nonneg (α:=ℝ) c]
  have ln := g.left_right.trans g.right_ground
  have c14 : coefficient L ≤ 57 := (coefficient_at pos (show L < 2^14 by omega)).trans (by norm_num)
  have om := RootAvoiderCount20258.actual_omitted (by omega : 9000≤N) (by omega : N<2^16)
    g.root_mem g.legal g.near_card g.root
  have raw := cost 57 8 c14 (by unfold Omitted; exact_mod_cast om)
  have first := project nlo (Nat.cast_nonneg _) hw raw (19/100) (8/25) (by norm_num [Check,Test])
  have w : (L:ℝ)+((N:ℝ)-R)≤8*N/25 := by
    unfold Width at first
    linarith only [first.2]
  have large := SourceDensity.half lo (by omega) g (by linarith only [first.1]) w
  have unit := SourceDensity.unit g large
  have sub : Omitted N c F⊆F := (Finset.filter_subset _ _).trans (actual_deleted_subset N 12 F)
  have less := few lo (by omega) g.legal sub
    (fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1)
    (fun S hs => by have := large S (sub hs) (Finset.mem_filter.mp hs).2; omega)
  have mid := project nlo (Nat.cast_nonneg _) hw (cost 57 (27/10) c14 less)
    (17/100) (8/25) (by norm_num [Check,Test])
  have size : 100*L<17*N := by exact_mod_cast (show 100*(L:ℝ)<17*N by linarith only [mid.1])
  have c11 : coefficient L ≤ 207/5 := (coefficient_at pos (show L < 2^11 by omega)).trans (by norm_num)
  have last := project nlo (Nat.cast_nonneg _) hw (cost (207/5) (27/10) c11 less)
    (79/500) (27/100) (by norm_num [Check,Test])
  exact ⟨by omega,by linarith only [last.2],unit,
    SourceDensity.dense lo (by omega) g (by linarith only [last.1]) w unit⟩

#print axioms actual
end
end JSP233.SourceAxes
