module

public import Erdos272.Counting.N712.GapCoreKernel

@[expose] public section
namespace JSP233.OutsideWindow
open StarCompletion SourceBridge208 NearAP36 IntrinsicTriples208 CoreUnionSource200000
open StarArithmetic130000 CorrelatedSource118533
open scoped Classical BigOperators
set_option autoImplicit false

private theorem cubic {n a e v t l b p r : ℝ} (lo : 704≤n) (hp : 0≤p)
    (hl : 0≤l) (lt : l<b) (mid : t≤2*l+b) (al : l*n≤a)
    (sz : t*n≤a+e) (de : (t-b)*n≤e) (pr : p*a^2≤v)
    (left : r≤704*p*l^2*(t-l)) (right : r≤704*p*b^2*(t-b))
    (en : 0≤e) (rn : 0≤r) : r*n^2≤e*v := by
  have nn : 0<n := by linarith only [lo]
  have an : 0≤a := le_trans (mul_nonneg hl nn.le) al
  have fee : r*n^2≤n/704*(r*n^2) := by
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

private theorem dense_price {N k u d r : ℕ} {A : Finset (Finset ℤ)} {S : Finset ℤ}
    (cases : (u=570 ∧ d=27 ∧ r=1) ∨ (u=579 ∧ d=36 ∧ r=2))
    (lo : 704≤N) (_kg : 543*N≤1000*k) (_hi : N≤2^12) (law : Legal (Ground N) A) (two : 2≤A.card)
    (dense : ∀ T∈A, u*N≤1000*T.card ∧ 1000*k+d*N≤1000*(T.card+1)) (hs : S∈A) (short : ¬k≤MaxAPSize S) :
    (r:ℝ)*(N:ℝ)^2≤(Pool S).card := by
  obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne (by omega : 1<A.card) S
  have overlap := AP_card_le_max (law.2 S hs T ht ne.symm) Finset.inter_subset_left
  have count := Finset.card_union_add_card_inter S T
  have size := Finset.card_le_card (Finset.union_subset (law.1 S hs) (law.1 T ht))
  rw [ground_card] at size
  have s := dense S hs
  have t := dense T ht
  have pay := actual_eight_star_source (by omega : N ≤ 2^18) (law.1 S hs) (by omega) (by omega)
  let a : ℝ := MaxAPSize S
  have lower : 92≤MaxAPSize S := by rcases cases with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> omega
  have better := DescentAvoiders.unit (MaxAPSize S)
  have bonus := DenseBonus118533.bonus_quadratic lower
  let v := (UnitBound (MaxAPSize S):ℝ)+(Bonus Primes (MaxAPSize S):ℝ)
  have mass : (Defect S:ℝ)*v≤(Pool S).card := by dsimp only [v]; exact_mod_cast pay
  apply le_trans _ mass
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have al : 99≤a := by dsimp only [a]; exact_mod_cast (show 99≤MaxAPSize S by omega)
    have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
    have price : 2550*a^2/10000≤v := by dsimp only [v]; nlinarith only [better,prod,al,bonus]
    have sz : 5700*(N:ℝ)≤10000*(a+Defect S) := by
      dsimp only [a]
      exact_mod_cast (show 5700*N≤10000*(MaxAPSize S+Defect S) by unfold Defect; omega)
    have realLo : (704:ℝ)≤N := by exact_mod_cast lo
    have en := Nat.cast_nonneg (α:=ℝ) (Defect S)
    have de : 270*(N:ℝ)≤10000*Defect S := by
      exact_mod_cast (show 270*N≤10000*Defect S by unfold Defect; omega)
    have least : 1400*(N:ℝ)≤10000*a := by
      dsimp only [a]
      exact_mod_cast (show 1400*N≤10000*MaxAPSize S by omega)
    apply cubic (a:=a) (p:=2550/10000) (t:=5700/10000) (l:=1400/10000) (b:=5430/10000)
      realLo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [least]) (by linarith only [sz]) (by linarith only [de])
      (by linarith only [price]) (by norm_num) (by norm_num) en (by norm_num)
  · have al : 112≤a := by dsimp only [a]; exact_mod_cast (show 112≤MaxAPSize S by omega)
    have prod := mul_le_mul_of_nonneg_right al (show 0≤a by linarith only [al])
    have price : 2720*a^2/10000≤v := by dsimp only [v]; nlinarith only [better,prod,al,bonus]
    have sz : 5790*(N:ℝ)≤10000*(a+Defect S) := by
      dsimp only [a]
      exact_mod_cast (show 5790*N≤10000*(MaxAPSize S+Defect S) by unfold Defect; omega)
    have realLo : (704:ℝ)≤N := by exact_mod_cast lo
    have en := Nat.cast_nonneg (α:=ℝ) (Defect S)
    have de : 360*(N:ℝ)≤10000*Defect S := by
      exact_mod_cast (show 360*N≤10000*Defect S by unfold Defect; omega)
    have least : 1580*(N:ℝ)≤10000*a := by
      dsimp only [a]
      exact_mod_cast (show 1580*N≤10000*MaxAPSize S by omega)
    apply cubic (a:=a) (p:=2720/10000) (t:=5790/10000) (l:=1580/10000) (b:=5430/10000)
      realLo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [least]) (by linarith only [sz]) (by linarith only [de])
      (by linarith only [price]) (by norm_num) (by norm_num) en (by norm_num)

private theorem few {N k r : ℕ} {A : Finset (Finset ℤ)}
    (lo : 704≤N) (hr : r≤5) (law : Legal (Ground N) A)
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
    (lo : 704≤N) (kg : 543*N≤1000*k) (hr : r≤5) (pos : 0<r) (law : Legal (Ground N) A)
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
          (fun S hs => GapCoreWindow.centre (by omega) (by omega) (law.1 S (sub hs)) (Finset.mem_filter.mp hs).2)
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

/-- Once every omitted member has size above 57 percent of the ground,
two such members meet in at least 14 percent. The short-AP exceptions
then spend one entire square of the ground in private triples. -/
theorem intermediate {N : ℕ} {A : Finset (Finset ℤ)}
    (lo : 704≤N) (hi : N≤2^12) (law : Legal (Ground N) A)
    (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 570*N<1000*S.card) :
    (A.card:ℝ)≤109/100*N := by
  let k := (543*N+999)/1000
  have kg : 543*N≤1000*k := by unfold k;omega
  have cap := count_by_price (r:=1) lo kg (by decide) (by decide) law (by unfold k;omega) bad
    (fun two _ => dense_price (.inl ⟨rfl,rfl,rfl⟩) lo kg hi law two
      (fun S hs => by have := dense S hs;unfold k;omega))
  have h : 100*(A.card:ℝ)≤109*N := by exact_mod_cast (show 100*A.card≤109*N by omega)
  linarith only [h]

theorem exceptional {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 704≤N) (kg : 543*N≤1000*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (dense : ∀ S∈A, 579*N≤1000*S.card ∧ 1000*k+36*N≤1000*(S.card+1)) :
    12*(A.filter fun S => ¬k≤MaxAPSize S).card≤N := by
  exact few (r:=2) lo (by decide) law (fun two _ => dense_price (.inr ⟨rfl,rfl,rfl⟩) lo kg hi law two dense)

theorem dense_crooked {N k : ℕ} {A : Finset (Finset ℤ)}
    (lo : 704≤N) (kg : 543*N≤1000*k) (hi : N≤2^12) (law : Legal (Ground N) A)
    (upper : 5*k≤4*N) (bad : ∀ S∈A, ¬IsAP S) (dense : ∀ S∈A, 579*N≤1000*S.card ∧ 1000*k+36*N≤1000*(S.card+1)) : A.card+2*k≤2*N+N/12 := by
  exact count_by_price (r:=2) lo kg (by decide) (by decide) law upper bad
    (fun two _ => dense_price (.inr ⟨rfl,rfl,rfl⟩) lo kg hi law two dense)

#print axioms dense_crooked
end JSP233.OutsideWindow
