module

public import Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradePair
open StarCompletion PrivatePairExistence FirstSparseCut20258 AnchorCompletion38 SparseSmall39
open IntrinsicTriples208 Density41
open GradeWeight (price)
open CenterFill (fits upper)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

/-- The two largest, over points of one transversal, of the minimum
sizes of a crooked member missing that point. -/
def charge (n h q a b : ℕ) :=
  let u := fun i => i*(n-2)-i*(i-1)/2
  (h-price b)*u a + (h-price a)*q*u b + (price b-1)*n

private def pairs (u m h q r : ℕ) :=
  (List.range' 3 (m-2)).all fun a => (List.range' 3 (a-2)).all fun b =>
    decide (charge u h q a b≤r*u)

private def grounds (l u q h r : ℕ) :=
  (List.range' l (u+1-l)).all fun n => decide (fits n n q h 0 (r*n))

private theorem scale {n u a : ℕ} (lo : 400≤n) (le : n≤u) (sm : a≤37) :
    DegreeBudget n a*u ≤ (a*(u-2)-a*(a-1)/2)*n := by
  have x := degreeBudget_closed n a (by omega) (by omega)
  have y := degreeBudget_closed u a (by omega) (by omega)
  have eq : a*(u-2)-a*(a-1)/2=DegreeBudget u a := by rw [Nat.choose_two_right] at y; omega
  rw [eq]
  have id {s : ℕ} (hs : 2≤s) (e : DegreeBudget s a+a.choose 2=a*(s-2)) :
      DegreeBudget s a+(a.choose 2+2*a)=a*s := by
    rw [←Nat.add_assoc,e,mul_comm 2,←Nat.mul_add,Nat.sub_add_cancel hs]
  have left := congrArg (· * u) (id (by omega) x)
  have right := congrArg (· * n) (id (by omega) y)
  linarith only [left,right,Nat.mul_le_mul_left (a.choose 2+2*a) le]

private theorem arithmetic {n m a b q : ℕ} (lo : 400≤n) (hi : n≤698)
    (cut : m<GradeLayers.ceiling n) (ba : b≤a) (am : a≤m) (lb : 3≤b)
    (range : q=1 ∨ q=2 ∧ 555≤n) :
    ∃ h r, (n+1)/2≤h ∧ fits n n q h 0 (r*n) ∧
      (h-price b)*DegreeBudget n a+(h-price a)*q*DegreeBudget n b+(price b-1)*n ≤ r*n := by
  have block {l u d h r : ℕ} (low : l≤n) (top : n≤u) (hp : (n+1)/2≤h)
      (md : m≤d) (maxd : d≤37) (ok : pairs u d h q r=true)
      (fit : grounds l u q h r=true) :
      (n+1)/2≤h ∧ fits n n q h 0 (r*n) ∧
      (h-price b)*DegreeBudget n a+(h-price a)*q*DegreeBudget n b+(price b-1)*n ≤ r*n := by
    have val := List.all_eq_true.mp ok a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    have paid := of_decide_eq_true (List.all_eq_true.mp val b (List.mem_range'_1.mpr ⟨lb,by omega⟩))
    refine ⟨hp,of_decide_eq_true (List.all_eq_true.mp fit n
      (List.mem_range'_1.mpr ⟨low,by omega⟩)),?_⟩
    apply le_of_mul_le_mul_right _ (by omega : 0<u)
    have s := Nat.mul_le_mul_left (h-price b) (scale (a:=a) lo top (by omega))
    have t := Nat.mul_le_mul_left ((h-price a)*q) (scale (a:=b) lo top (by omega))
    unfold charge at paid
    dsimp only at paid
    linarith only [s,t,Nat.mul_le_mul_right n paid]
  unfold GradeLayers.ceiling GradeWindow.lastSize GradeWindow.cutoff at cut
  by_cases one : q=1
  swap
  · have two : q=2 := by omega
    by_cases early : n≤565
    · exact ⟨430,19620,block (l:=555) (u:=565) (d:=35) (by omega) early (by omega)
        (by split_ifs at cut <;> omega) (by decide) (by rw [two]; as_aux_lemma => decide +kernel)
        (by rw [two]; as_aux_lemma => decide +kernel)⟩
    exact ⟨442,20500,block (l:=566) (u:=698) (d:=37) (by omega) hi (by omega)
      (by split_ifs at cut <;> omega) (by decide) (by rw [two]; as_aux_lemma => decide +kernel)
      (by
        rw [two]
        unfold grounds
        iterate 13 (apply GradeRange.chunk 10; · as_aux_lemma => decide +kernel)
        decide +kernel)⟩
  by_cases i : n≤403
  · exact ⟨328,10150,block (l:=400) (u:=403) (d:=32) lo i (by omega) (by split_ifs at cut <;> omega)
      (by decide) (by rw [one]; as_aux_lemma => decide +kernel) (by rw [one]; as_aux_lemma => decide +kernel)⟩
  by_cases j : n≤413
  · exact ⟨330,10450,block (l:=404) (u:=413) (d:=33) (by omega) j (by omega) (by split_ifs at cut <;> omega)
      (by decide) (by rw [one]; as_aux_lemma => decide +kernel) (by rw [one]; as_aux_lemma => decide +kernel)⟩
  by_cases k : n≤425
  · exact ⟨338,10995,block (l:=414) (u:=425) (d:=34) (by omega) k (by omega) (by split_ifs at cut <;> omega)
      (by decide) (by rw [one]; as_aux_lemma => decide +kernel) (by rw [one]; as_aux_lemma => decide +kernel)⟩
  by_cases v : n≤552
  · exact ⟨350,11600,block (l:=426) (u:=552) (d:=34) (by omega) v (by omega) (by split_ifs at cut <;> omega)
      (by decide) (by rw [one]; as_aux_lemma => decide +kernel) (by
        rw [one]
        unfold grounds
        iterate 12 (apply GradeRange.chunk 10; · as_aux_lemma => decide +kernel)
        decide +kernel)⟩
  exact ⟨461,17000,block (l:=553) (u:=698) (d:=37) (by omega) (by omega) (by omega) (by split_ifs at cut <;> omega)
      (by decide) (by rw [one]; as_aux_lemma => decide +kernel) (by
        rw [one]
        unfold grounds
        iterate 14 (apply GradeRange.chunk 10; · as_aux_lemma => decide +kernel)
        decide +kernel)⟩

/-- Points of the transversal belonging to every short member of size at least three. -/
noncomputable def sharedPoints (F : Finset (Finset ℤ)) (P : Finset ℤ) (d : ℕ) :=
  P.filter fun z => ∀ S∈F, 3≤S.card → S.card≤d → z∈S

/-- Keep at most k of the remaining charges at the second largest value.
All other points have an omitting transversal of size at most d. -/
private theorem split_degree {F A : Finset (Finset ℤ)} {P : Finset ℤ} {x : ℤ} {f : ℤ → ℕ}
    {N b k d : ℕ} (hx : x∈P) (first : b≤f x)
    (second : ∀ z∈P.erase x, f z≤b)
    (hit : ∀ z∈P, ∀ S∈F, 3≤S.card → z∉S → f z≤S.card)
    (degree : ∀ z∈P, (RootPart A z).card≤DegreeBudget N (f z))
    (lim : k≤P.card-1) (cap : b≤d ∨ (sharedPoints F P d).card≤k+1) :
    ∑ z∈P.erase x, (RootPart A z).card ≤
      k*DegreeBudget N b+(P.card-1-k)*DegreeBudget N (min b d) := by
  let Q := P.erase x
  let R := Q.filter fun z => d<f z
  let u := DegreeBudget N b
  let v := DegreeBudget N (min b d)
  have vu : v≤u := degreeBudget_mono N (min_le_left ..)
  have cost : R.card*(u-v)≤k*(u-v) := by
    by_cases small : b≤d
    · simp [v,u,min_eq_left small]
    have forced (z) (hz : z∈P) (large : d<f z) : z∈sharedPoints F P d :=
      Finset.mem_filter.mpr ⟨hz,fun S hs tri sz => Classical.byContradiction
        fun miss => not_le_of_gt large ((hit z hz S hs tri miss).trans sz)⟩
    have inc : insert x R⊆sharedPoints F P d := Finset.insert_subset
      (forced x hx ((not_le.mp small).trans_le first)) (by
        intro z hz
        obtain ⟨q,m⟩ := Finset.mem_filter.mp hz
        exact forced z (Finset.mem_erase.mp q).2 m)
    have bound := (Finset.card_le_card inc).trans (cap.resolve_left small)
    rw [Finset.card_insert_of_notMem (by simp [R,Q])] at bound
    exact Nat.mul_le_mul_right _ (by omega)
  have each (z) (hz : z∈Q) : (RootPart A z).card≤v+(if d<f z then u-v else 0) := by
    apply (degree z (Finset.mem_erase.mp hz).2).trans
    split
    · rw [Nat.add_sub_of_le vu]
      exact degreeBudget_mono N (second z hz)
    rw [Nat.add_zero]
    exact degreeBudget_mono N (le_min (second z hz) (by omega))
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,show Q.card=P.card-1 from Finset.card_erase_of_mem hx] at sum
  refine sum.trans ((Nat.add_le_add_left cost _).trans ?_)
  change (P.card-1)*v+k*(u-v) ≤ k*u+(P.card-1-k)*v
  rw [Nat.mul_sub,Nat.sub_mul (P.card-1) k v]
  have := Nat.mul_le_mul_right v lim
  have := Nat.mul_le_mul_left k vu
  omega

/-- Each numerical test may choose its own length threshold and rank. -/
def Possible (n m : ℕ) (F : Finset (Finset ℤ)) : Prop :=
  ∃ P∈F, 2≤P.card ∧ (∀ S∈F, P.card≤S.card) ∧ ∃ a b, 3≤b ∧ b≤a ∧ a≤m ∧
    (∃ x∈P, ∃ y∈P, x≠y ∧ ∀ S∈F, 3≤S.card → S.card<b → x∈S ∧ y∈S) ∧
    ∀ d k, k≤P.card-1 → (b≤d ∨ (sharedPoints F P d).card≤k+1) →
    ∀ h r, (n+1)/2≤h → fits n n (P.card-1) h 0 r →
      r < (h-price b)*DegreeBudget n a+(h-price a)*
        (k*DegreeBudget n b+(P.card-1-k)*DegreeBudget n (min b d))+(price b-1)*n

theorem necessary {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) : Possible N m F := by
  obtain ⟨P,hp,pt,_,leastP⟩ := GradeWeight.minimum law bad cut
  let H := F.filter fun S => 3≤S.card
  have inc : CrookedMembers F⊆H := by
    intro S hs
    obtain ⟨hf,out⟩ := Finset.mem_filter.mp hs
    have ne := SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) hf
    refine Finset.mem_filter.mpr ⟨hf,?_⟩
    by_contra! sm
    exact out (nonempty_card_le_two_isAP ne (by omega))
  have pick (z : ℤ) (hz : z∈P) :
      ∃ U∈H, z∉U ∧ U.card≤m ∧ ∀ S∈H, z∉S → U.card≤S.card := by
    obtain ⟨R,hr,miss,sz⟩ := cut.crooked z (law.1 P hp hz)
    have mem : R∈H.filter (fun S => z∉S) := Finset.mem_filter.mpr ⟨inc hr,miss⟩
    obtain ⟨U,hu,least⟩ := Finset.exists_min_image _ Finset.card ⟨R,mem⟩
    exact ⟨U,(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2,(least R mem).trans sz,
      fun S hs out => least S (Finset.mem_filter.mpr ⟨hs,out⟩)⟩
  choose! V mem cond using pick
  let f := fun z => (V z).card
  obtain ⟨x,hx,first⟩ := Finset.exists_max_image P f (Finset.card_pos.mp (by omega))
  let Q := P.erase x
  have card : Q.card=P.card-1 := Finset.card_erase_of_mem hx
  obtain ⟨y,hy,second⟩ := Finset.exists_max_image Q f (Finset.card_pos.mp (by omega))
  obtain ⟨ne,yp⟩ := Finset.mem_erase.mp hy
  let q := P.card-1
  have ma : f x≤m := (cond x hx).2.1
  have low : 3≤f y := (Finset.mem_filter.mp (mem y yp)).2
  have ba := first y yp
  refine ⟨P,hp,pt,leastP,f x,f y,low,ba,ma,⟨x,hx,y,yp,ne.symm,?_⟩,?_⟩
  · intro S hs tri len
    exact ⟨Classical.byContradiction fun miss => (not_le_of_gt len) (ba.trans ((cond x hx).2.2 S (Finset.mem_filter.mpr ⟨hs,tri⟩) miss)),
      Classical.byContradiction fun miss => (not_le_of_gt len) ((cond y yp).2.2 S (Finset.mem_filter.mpr ⟨hs,tri⟩) miss)⟩
  intro d k lim cap h r rate fit
  by_contra! budget
  have top := cut.sparse
  apply not_le_of_gt bad
  apply upper le_rfl le_rfl (by omega : 62≤N) law fit
    (fun {S} hs _ => by have := leastP S hs; omega) (by omega)
  intro A sub
  have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
  have degree (z) (hz : z∈P) : (RootPart A z).card≤DegreeBudget N (f z) :=
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans
      (MixedOmitter20258.actual_degree law (Finset.mem_filter.mp (mem z hz)).1 (cond z hz).1)
  have left : (A.filter fun S => x∈S).card≤DegreeBudget N (f x) := degree x hx
  have right : (A.filter fun S => x∉S).card ≤
      k*DegreeBudget N (f y)+(q-k)*DegreeBudget N (min (f y) d) := by
    have cover : (A.filter fun S => x∉S)⊆Q.biUnion (RootPart A) := by
      intro S hs
      obtain ⟨ha,miss⟩ := Finset.mem_filter.mp hs
      obtain ⟨z,hz⟩ := isAP_nonempty (law.2 P hp S (inside ha) (by rintro rfl; exact miss hx))
      obtain ⟨zp,zs⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_erase.mpr ⟨by rintro rfl; exact miss zs,zp⟩,
        Finset.mem_filter.mpr ⟨ha,zs⟩⟩
    apply (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ?_)
    exact split_degree hx ba second (fun z hz S hs tri =>
      (cond z hz).2.2 S (Finset.mem_filter.mpr ⟨hs,tri⟩)) degree lim cap
  let D := A.filter fun S => x∈S ∧ y∈S
  have both : D.card≤N := by
    by_cases pos : D.Nonempty
    · have inc : D⊆A := Finset.filter_subset _ _
      have lawD : Legal (Ground N) D := ⟨fun S hs => law.1 S (inside (inc hs)),
        fun S hs R hr => law.2 S (inside (inc hs)) R (inside (inc hr))⟩
      have cnt := actual_two_point_crooked_ground_capacity _ D y x ne pos lawD
        (fun S hs => (Finset.mem_filter.mp (sub (inc hs))).2)
        (fun S hs => (Finset.mem_filter.mp hs).2.2) (fun S hs => (Finset.mem_filter.mp hs).2.1)
      rw [ground_card] at cnt
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp pos,Finset.card_empty]; omega
  have each (S) (hs : S∈A) :
      h≤(Pool S).card+(if x∈S then h-price (f y) else 0)+
        (if x∉S then h-price (f x) else 0)+(if x∈S ∧ y∈S then price (f y)-1 else 0) := by
    obtain ⟨hf,out⟩ := Finset.mem_filter.mp (sub hs)
    have one := GradeAvoiders.one_triple (by omega) (law.1 S hf) out
      (Finset.card_pos.mp (by have := (Finset.mem_filter.mp (inc (sub hs))).2; omega))
    have pay {i : ℕ} (high : i≤m) (len : i≤S.card) : price i≤(Pool S).card := by
      unfold price
      split
      · exact UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S hf) out
          (by omega) (by omega) len le_rfl
      exact one
    by_cases a : x∈S
    · by_cases b : y∈S
      · simp only [a,b,ite_true,and_self,not_true_eq_false,ite_false]; omega
      have := pay (ba.trans ma) ((cond y yp).2.2 S (inc (sub hs)) b)
      simp only [a,b,ite_true,not_true_eq_false,and_false,ite_false]; omega
    have := pay ma ((cond x hx).2.2 S (inc (sub hs)) a)
    simp only [a,ite_false,false_and,not_false_eq_true,ite_true]; omega
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
    Finset.sum_const,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul] at sum
  have l := Nat.mul_le_mul_right (h-price (f y)) left
  have u := Nat.mul_le_mul_right (h-price (f x)) right
  have v := Nat.mul_le_mul_right (price (f y)-1) both
  change (h-price (f y))*DegreeBudget N (f x)+(h-price (f x))*
    (k*DegreeBudget N (f y)+(q-k)*DegreeBudget N (min (f y) d))+
    (price (f y)-1)*N ≤ r at budget
  unfold D at v
  simp only [Nat.zero_mul,Nat.add_zero]
  linarith only [l,u,v,sum,budget]

def rankedCharge (N h t k d a b : ℕ) :=
  let u := fun i => i*(N-2)-i*(i-1)/2
  (h-price b)*u a+(h-price a)*(k*u b+(t-1-k)*u (min b d))+(price b-1)*N

/-- A rank test gives a shared subset of a smallest member. -/
theorem concentrated {N m t d k h r : ℕ} {F : Finset (Finset ℤ)} (ok : Possible N m F)
    (nm : m+1≤N) (lim : k+2≤t) (least : ∀ S∈F, t≤S.card) (hit : ∃ S∈F, S.card≤t)
    (rate : (N+1)/2≤h) (fit : fits N N (t-1) h 0 r)
    (tab : (List.range' 3 (m-2)).all (fun a => (List.range' 3 (a-2)).all fun b =>
      decide (rankedCharge N h t k d a b≤r))=true) :
    ∃ P∈F, P.card=t ∧ k+2≤(sharedPoints F P d).card := by
  obtain ⟨P,hp,_,low,a,b,lb,ba,am,_,test⟩ := ok
  obtain ⟨V,hv,v⟩ := hit
  have eq := le_antisymm ((low V hv).trans v) (least P hp)
  refine ⟨P,hp,eq,?_⟩
  by_contra! few
  specialize test d k (by omega) (.inr (by omega))
  rw [eq] at test
  have row := List.all_eq_true.mp tab a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  have paid := of_decide_eq_true (List.all_eq_true.mp row b (List.mem_range'_1.mpr ⟨lb,by omega⟩))
  have id {s : ℕ} (ms : s≤m) : s*(N-2)-s*(s-1)/2=DegreeBudget N s := by
    have z := degreeBudget_closed N s (by omega) (by omega)
    rw [Nat.choose_two_right] at z
    omega
  unfold rankedCharge at paid
  dsimp only at paid
  rw [id am,id (ba.trans am),id ((min_le_left b d).trans (ba.trans am))] at paid
  exact not_le_of_gt (test h r rate fit) paid

/-- A numerical lower bound on the second ranked length forces two
common points for every member from size three to the specified size. -/
theorem shared {N m t d h r : ℕ} {F : Finset (Finset ℤ)} (ok : Possible N m F)
    (nm : m+1≤N) (least : ∀ S∈F, t≤S.card) (hit : ∃ S∈F, S.card≤t)
    (rate : (N+1)/2≤h) (fit : fits N N (t-1) h 0 r)
    (tab : (List.range' 3 (m-2)).all (fun a => (List.range' 3 (min a d-2)).all fun b =>
      decide (charge N h (t-1) a b≤r))=true) :
    ∃ x y : ℤ, x≠y ∧ ∀ S∈F, 3≤S.card → S.card≤d → x∈S ∧ y∈S := by
  obtain ⟨P,hp,_,low,a,b,lb,ba,am,⟨x,_,y,_,ne,common⟩,test⟩ := ok
  refine ⟨x,y,ne,fun S hs tri sz => common S hs tri ?_⟩
  by_contra! fail
  obtain ⟨V,hv,v⟩ := hit
  have eq := le_antisymm ((low V hv).trans v) (least P hp)
  specialize test b 0 (by omega) (.inl le_rfl)
  simp only [eq,min_self,Nat.zero_mul,Nat.zero_add,Nat.sub_zero,←Nat.mul_assoc] at test
  have row := List.all_eq_true.mp tab a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  have paid := of_decide_eq_true (List.all_eq_true.mp row b (List.mem_range'_1.mpr ⟨lb,by omega⟩))
  have id {s : ℕ} (ms : s≤m) : s*(N-2)-s*(s-1)/2=DegreeBudget N s := by
    have k := degreeBudget_closed N s (by omega) (by omega)
    rw [Nat.choose_two_right] at k
    omega
  unfold charge at paid
  dsimp only at paid
  rw [id am,id (ba.trans am)] at paid
  exact not_le_of_gt (test h r rate fit) paid

/-- No remaining middle cut admits a pair. From 555 onward the
stronger shadow estimate for minimum size three excludes triples too. -/
theorem lower {N m : ℕ} {F : Finset (Finset ℤ)} (lo : 400≤N) (hi : N≤698)
    (cap : m<GradeLayers.ceiling N) (possible : Possible N m F) :
    ∀ S∈F, (if 555≤N then 4 else 3)≤S.card := by
  obtain ⟨P,_,pt,least,a,b,lb,ba,am,_,test⟩ := possible
  suffices (if 555≤N then 4 else 3)≤P.card from fun S hs => this.trans (least S hs)
  by_contra! small
  have range : P.card-1=1 ∨ P.card-1=2 ∧ 555≤N := by split_ifs at small <;> omega
  obtain ⟨h,r,rate,fit,budget⟩ := arithmetic lo hi cap ba am lb range
  specialize test b 0 (by omega) (.inl le_rfl)
  simp only [min_self,Nat.zero_mul,Nat.zero_add,Nat.sub_zero,←Nat.mul_assoc] at test
  exact not_le_of_gt (test h _ rate fit) budget

theorem minimum {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) (cap : m<GradeLayers.ceiling N) :
    ∀ S∈F, (if 555≤N then 4 else 3)≤S.card :=
  lower lo hi cap (necessary lo hi law bad cut)

end JSP233.GradePair
