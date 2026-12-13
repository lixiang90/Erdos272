module

public import Erdos272.Counting.N3400.CoverKernel

@[expose] public section
namespace JSP233.SymmetricWindow
open StarCompletion SourceBridge208 NearAP36 IntrinsicTriples208 CoreUnionSource200000
open scoped Classical BigOperators
set_option autoImplicit false

/-- Long progressions are intervals containing the same middle segment. -/
theorem centre {N k : ℕ} {S : Finset ℤ} (lo : 20≤N) (kg : 11*N≤20*k)
    (ground : S⊆Ground N) (long : k≤MaxAPSize S) :
    Finset.Icc ((N:ℤ)-(↑(k:ℕ))+1) (↑(k:ℕ):ℤ)⊆S := by
  have := maxAPSize_le_card S
  obtain ⟨a,d,pos,sub,_⟩ := MaximumCore208.actual_maximum_core (by omega) ground
  have bounds (i : ℕ) (hi : i<MaxAPSize S) :
      1≤(a:ℤ)+i*(d:ℤ) ∧ (a:ℤ)+i*(d:ℤ)≤N :=
    (mem_ground N _).mp (ground (sub ((mem_grid ..).mpr ⟨i,hi,rfl⟩)))
  have h0 := (bounds 0 (by omega)).1
  have h1 := (bounds (MaxAPSize S-1) (by omega)).2
  have hd : d=1 := by
    by_contra ne
    have prod := mul_le_mul_of_nonneg_left (by omega : (2:ℤ)≤d) (Int.natCast_nonneg (MaxAPSize S-1))
    simp only [Nat.cast_zero,zero_mul] at h0
    omega
  subst d
  simp only [Nat.cast_one,Nat.cast_zero,mul_one] at h0 h1
  intro z hz
  obtain ⟨low,high⟩ := Finset.mem_Icc.mp hz
  exact sub ((mem_grid ..).mpr ⟨(z-a).toNat,by omega,by simp only [Nat.cast_one,mul_one]; omega⟩)

/-- On this interval the cubic x²(t-x) lies above its chord. For x≥b
use the independent lower bound for the defect. -/
private theorem cubic {n a e v t l b p r : ℝ} (lo : 1264≤n) (hp : 0≤p)
    (hl : 0≤l) (lt : l<b) (mid : t≤2*l+b) (al : l*n≤a)
    (sz : t*n≤a+e) (de : (t-b)*n≤e) (pr : p*a^2≤v)
    (left : r≤1264*p*l^2*(t-l)) (right : r≤1264*p*b^2*(t-b))
    (en : 0≤e) (rn : 0≤r) : r*n^2≤e*v := by
  have nn : 0<n := by linarith only [lo]
  have an : 0≤a := le_trans (mul_nonneg hl nn.le) al
  have fee : r*n^2≤n/1264*(r*n^2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (mul_nonneg rn (sq_nonneg n))]
  apply fee.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left pr en)
  by_cases up : a≤b*n
  · have ln := sub_nonneg.mpr al
    have bn := sub_nonneg.mpr up
    have d : 0<(b-l)*n := mul_pos (sub_pos.mpr lt) nn
    have k : 0≤a+(l+b-t)*n := by linarith only [al,mul_le_mul_of_nonneg_right mid nn.le]
    apply le_of_mul_le_mul_left _ d
    linarith only [mul_le_mul_of_nonneg_right left (mul_nonneg bn (pow_nonneg nn.le 3)),
      mul_le_mul_of_nonneg_right right (mul_nonneg ln (pow_nonneg nn.le 3)),
      mul_nonneg hp (mul_nonneg d.le (mul_nonneg (sub_nonneg.mpr sz) (sq_nonneg a))),
      mul_nonneg hp (mul_nonneg d.le (mul_nonneg ln (mul_nonneg bn k)))]
  · have sq := pow_le_pow_left₀ (mul_nonneg (hl.trans lt.le) nn.le) (le_of_not_ge up) 2
    linarith only [mul_le_mul_of_nonneg_right right (pow_nonneg nn.le 3),
      mul_nonneg hp (mul_nonneg en (sub_nonneg.mpr sq)),
      mul_nonneg hp (mul_nonneg (sq_nonneg (b*n)) (sub_nonneg.mpr de))]

theorem dense_price {N k : ℕ} {A : Finset (Finset ℤ)} {S : Finset ℤ}
    (lo : 1264≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A) (two : 2≤A.card)
    (dense : ∀ T∈A, 1000*k+50*N≤1000*(T.card+1)) (hs : S∈A) (short : ¬k≤MaxAPSize S) :
    5*(N:ℝ)^2≤(Pool S).card := by
  obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne (by omega : 1<A.card) S
  have overlap := AP_card_le_max (law.2 S hs T ht ne.symm) Finset.inter_subset_left
  have count := Finset.card_union_add_card_inter S T
  have size := Finset.card_le_card (Finset.union_subset (law.1 S hs) (law.1 T ht))
  rw [ground_card] at size
  have s := dense S hs
  have t := dense T ht
  have pay := actual_union_core_source (S:=S) (by omega)
  let a : ℝ := MaxAPSize S
  have al : 250≤a := by dsimp only [a]; exact_mod_cast (show 250≤MaxAPSize S by omega)
  have bound' : MaxAPSize S≤2^12 := (maxAPSize_le_card S).trans
    ((show S.card≤N by simpa only [ground_card] using Finset.card_le_card (law.1 S hs)).trans hi)
  have better : 27*(a:ℝ)^2/100-15*a/4≤UnitBound (MaxAPSize S) := by
    convert AnalyticCore180000.unit_quadratic
      (PrimeReciprocal180000.prime_reciprocal_half bound' (by decide : 1≤12)) using 1
    push_cast
    ring
  have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
  have price : 255*a^2/1000≤UnitBound (MaxAPSize S) := by nlinarith only [better,prod,al]
  have mass : (Defect S:ℝ)*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by exact_mod_cast pay
  apply le_trans _ mass
  have sz : 5992*(N:ℝ)≤10000*(a+Defect S) := by
    dsimp only [a]
    exact_mod_cast (show 5992*N≤10000*(MaxAPSize S+Defect S) by unfold Defect; omega)
  have realLo : (1264:ℝ)≤N := by exact_mod_cast lo
  have en := Nat.cast_nonneg (α:=ℝ) (Defect S)
  by_cases up : 54*(N:ℝ)≤100*a
  · have pa := mul_le_mul_of_nonneg_right (show (625:ℝ)≤a by linarith only [up,realLo])
      (show 0≤a by linarith only [al])
    have high : (264/1000)*a^2≤UnitBound (MaxAPSize S) := by linarith only [better,pa]
    apply cubic (a:=a) (p:=264/1000) (t:=5992/10000) (l:=54/100) (b:=5492/10000)
      realLo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [up]) (by linarith only [sz]) _ high (by norm_num) (by norm_num) en (by norm_num)
    have : 500*(N:ℝ)≤10000*Defect S := by
      exact_mod_cast (show 500*N≤10000*Defect S by unfold Defect; omega)
    linarith only [this]
  have least : 197*(N:ℝ)≤1000*a := by
    dsimp only [a]
    exact_mod_cast (show 197*N≤1000*MaxAPSize S by omega)
  apply cubic (a:=a) (p:=255/1000) (t:=5992/10000) (l:=197/1000) (b:=54/100)
    realLo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [least]) (by linarith only [sz]) (by linarith only [sz,up])
    (by linarith only [price]) (by norm_num) (by norm_num) en (by norm_num)

private theorem initial_price {N k : ℕ} {A : Finset (Finset ℤ)} {S : Finset ℤ}
    (lo : 1264≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A) (two : 2≤A.card)
    (dense : ∀ T∈A, 1000*k+24*N≤1000*(T.card+1)) (hs : S∈A) (short : ¬k≤MaxAPSize S) :
    2*(N:ℝ)^2≤(Pool S).card := by
  obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne (by omega : 1<A.card) S
  have overlap := AP_card_le_max (law.2 S hs T ht ne.symm) Finset.inter_subset_left
  have count := Finset.card_union_add_card_inter S T
  have size := Finset.card_le_card (Finset.union_subset (law.1 S hs) (law.1 T ht))
  rw [ground_card] at size
  have s := dense S hs
  have t := dense T ht
  have pay := actual_union_core_source (S:=S) (by omega)
  let a : ℝ := MaxAPSize S
  have al : 185≤a := by dsimp only [a]; exact_mod_cast (show 185≤MaxAPSize S by omega)
  have bound' : MaxAPSize S≤2^12 := (maxAPSize_le_card S).trans
    ((show S.card≤N by simpa only [ground_card] using Finset.card_le_card (law.1 S hs)).trans hi)
  have better : 27*(a:ℝ)^2/100-15*a/4≤UnitBound (MaxAPSize S) := by
    convert AnalyticCore180000.unit_quadratic
      (PrimeReciprocal180000.prime_reciprocal_half bound' (by decide : 1≤12)) using 1
    push_cast
    ring
  have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
  have price : 249*a^2/1000≤UnitBound (MaxAPSize S) := by nlinarith only [better,prod,al]
  have mass : (Defect S:ℝ)*(UnitBound (MaxAPSize S):ℝ)≤(Pool S).card := by exact_mod_cast pay
  apply le_trans _ mass
  apply cubic (a:=a) (p:=249/1000) (t:=5732/10000) (l:=146/1000) (b:=55/100)
    (by exact_mod_cast lo) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _
    (by linarith only [price]) (by norm_num) (by norm_num) (Nat.cast_nonneg _) (by norm_num)
  · have : 146*(N:ℝ)≤1000*MaxAPSize S := by exact_mod_cast (show 146*N≤1000*MaxAPSize S by omega)
    dsimp only [a]; linarith only [this]
  · have : 5732*(N:ℝ)≤10000*((MaxAPSize S:ℝ)+Defect S) := by
      exact_mod_cast (show 5732*N≤10000*(MaxAPSize S+Defect S) by unfold Defect; omega)
    dsimp only [a]; linarith only [this]
  · have : 232*(N:ℝ)≤10000*Defect S := by
      exact_mod_cast (show 232*N≤10000*Defect S by unfold Defect; omega)
    linarith only [this]

private theorem few {N k r : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1264≤N) (hr : r≤5) (law : Legal (Ground N) A)
    (price : 2≤A.card → ∀ S∈A, ¬k≤MaxAPSize S → (r:ℝ)*(N:ℝ)^2≤(Pool S).card) :
    6*r*(A.filter fun S => ¬k≤MaxAPSize S).card≤N := by
  classical
  by_cases two : 2≤A.card
  · let D := A.filter fun S => ¬k≤MaxAPSize S
    have off : 6*r*D.card≤N := by
      have cap := actual_capacity law
      rw [ground_card] at cap
      have bound : (∑ S∈A,((Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
      have paid : (D.card:ℝ)*((r:ℝ)*(N:ℝ)^2)≤(N.choose 3:ℝ) := calc
        _ = ∑ _S∈D, (r:ℝ)*(N:ℝ)^2 := by simp
        _ ≤ ∑ S∈D,((Pool S).card:ℝ) := Finset.sum_le_sum (fun S hs =>
          price two S (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2)
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)).trans bound
      rw [APResidual208.cast_choose_three] at paid
      have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
      have res : 6*(r:ℝ)*(D.card:ℝ)≤N := by
        apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2 by positivity)
        nlinarith only [paid,mul_le_mul_of_nonneg_right pos (Nat.cast_nonneg (α:=ℝ) N),pos]
      exact_mod_cast res
    exact off
  · have := Finset.card_filter_le A (fun S => ¬k≤MaxAPSize S)
    have := Nat.mul_le_mul_right (A.filter fun S => ¬k≤MaxAPSize S).card hr
    rw [Nat.mul_assoc]
    omega

private theorem count_by_price {N k r : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1264≤N) (kg : 55*N≤100*k) (hr : r≤5) (pos : 0<r) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S)
    (price : 2≤A.card → ∀ S∈A, ¬k≤MaxAPSize S → (r:ℝ)*(N:ℝ)^2≤(Pool S).card) : A.card+2*k≤2*N+N/(6*r) := by
  classical
  by_cases two : 2≤A.card
  · let K := Finset.Icc ((N:ℤ)-k+1) (k:ℤ)
    let L := A.filter fun S => k≤MaxAPSize S
    let D := A.filter fun S => ¬k≤MaxAPSize S
    have sub : L⊆A := Finset.filter_subset _ _
    have onK : L.card+2*k≤2*N := by
      by_cases ne : L.Nonempty
      · have len : 2*k≤N+K.card := by dsimp only [K]; rw [Int.card_Icc]; omega
        have ap : IsAP K := UnitPrivate32.icc_isAP _ _ (by omega)
        have cap := AnchorGeometry38.actual_arbitrary_AP_anchor_ground_capacity (Ground N) K L
          ap (by omega) ne ⟨fun S hs => law.1 S (sub hs),fun S hs T ht => law.2 S (sub hs) T (sub ht)⟩
          (fun S hs => bad S (sub hs))
          (fun S hs => centre (by omega) (by omega) (law.1 S (sub hs)) (Finset.mem_filter.mp hs).2)
        rw [ground_card] at cap
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]; omega
    have off : 6*r*D.card≤N := few lo hr law price
    have div : D.card≤N/(6*r) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      rwa [Nat.mul_comm]
    have split : L.card+D.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) _
    omega
  · have := Nat.zero_le (N/(6*r))
    omega

theorem exceptional {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1264≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (dense : ∀ S∈A, 1000*k+50*N≤1000*(S.card+1)) :
    30*(A.filter fun S => ¬k≤MaxAPSize S).card≤N := by
  exact few (r:=5) lo (by decide) law (fun two _ => dense_price lo kg hi law two dense)

theorem dense_crooked {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1264≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 1000*k+50*N≤1000*(S.card+1)) : A.card+2*k≤2*N+N/30 := by
  exact count_by_price (r:=5) lo kg (by decide) (by decide) law upper bad
    (fun two _ => dense_price lo kg hi law two dense)

theorem initial_count {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 1264≤N) (kg : 55*N≤100*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 1000*k+24*N≤1000*(S.card+1)) : A.card+2*k≤2*N+N/12 := by
  exact count_by_price (r:=2) lo kg (by decide) (by decide) law upper bad
    (fun two _ => initial_price lo kg hi law two dense)

#print axioms dense_crooked
end JSP233.SymmetricWindow
