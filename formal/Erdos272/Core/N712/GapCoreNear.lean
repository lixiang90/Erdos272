module

public import Erdos272.Core.N712.GapCoreAway
public import Erdos272.Resources.PairEnvelope208

@[expose] public section
namespace JSP233.GapCore
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open ActualRun200000 CoreNormal200000 CorePairHull200000 PairPool200000
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {S P : Finset ℤ} {d p x : ℤ}

private theorem between {R : Finset ℤ} {u a z c : ℤ} (r : APAt u c R)
    (m : x∈R) (b : z∈R) (ord : (x≤a ∧ a≤z) ∨ (z≤a ∧ a≤x))
    (dv : u∣a-x) : a∈R := by
  rcases ord with h|h
  · exact apAt_fill r m b h.1 h.2 dv
  exact apAt_fill r b m h.1 h.2
    (by simpa only [sub_add_sub_cancel] using dvd_add dv (apAt_dvd_sub r b m))

private theorem missing (hp : MaximalAPCore S P) (atP : APAt d p P)
    {a v : ℤ} (ha : a∈P) (sg : v=d ∨ v= -d) (out : a-v∉P) : a-v∉S := by
  intro mem
  have h : a-v∈S \ P := Finset.mem_sdiff.mpr ⟨mem,out⟩
  have ap : APAt d (a-v) {a-v,a} := by
    have hd := atP.1
    rcases sg with s|s <;> subst v
    · have t := PairEnvelope208.pair_APAt (show a-d<a by omega)
      rwa [show a-(a-d)=d by ring] at t
    · have t := PairEnvelope208.pair_APAt (show a<a- -d by omega)
      rw [show a- -d-a=d by ring, Finset.pair_comm] at t
      exact apAt_rebase t (by simp)
  have sub : {a-v,a}⊆S := Finset.insert_subset_iff.mpr
    ⟨mem,Finset.singleton_subset_iff.mpr (hp.1 ha)⟩
  exact Finset.disjoint_left.mp (same_step_run_disjoint_core hp atP h) ha
    (covers_subset_run sub ap (by simp) (by simp))

/-- Choose the orientation that starts at the nearer endpoint. -/
private theorem orient (hp : APAt d p P) (ne : P.Nonempty) (out : x∉P)
    (dv : d∣x-p) :
    ∃ (v : ℤ) (k : ℕ), (v=d ∨ v= -d) ∧ 0<k ∧
      (∀ i : ℕ, i<P.card → x+v*k+v*i∈P) ∧
      (∀ y∈P, (v>0 ∧ x+v*k≤y) ∨ (v<0 ∧ y≤x+v*k)) := by
  let a := P.min' ne
  let b := P.max' ne
  have ha : a∈P := Finset.min'_mem P ne
  have hb : b∈P := Finset.max'_mem P ne
  have hd := hp.1
  have align (z) (hz : z∈P) : d∣z-x := by
    obtain ⟨_,_,_,f⟩ := hp
    simpa only [sub_sub_sub_cancel_right] using dvd_sub ((f z).mp hz).2.2 dv
  have grid (i : ℕ) (hi : i<P.card) : a+d*i∈P := by
    exact (show (Finset.range P.card).image (fun i : ℕ => a+d*i)⊆P by
      exact (apAt_eq_range hp ne).symm.subset) (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)
  by_cases low : x<a
  · obtain ⟨j,hj⟩ := align _ ha
    have pos : 0<j := pos_of_mul_pos_right (show 0<d*j by omega) hd.le
    have eq : x+d*(j.toNat:ℤ)=a := by rw [Int.toNat_of_nonneg pos.le];omega
    refine ⟨d,j.toNat,.inl rfl,by omega,?_⟩
    rw [eq]
    exact ⟨grid,fun y hy => .inl ⟨hd,Finset.min'_le P y hy⟩⟩
  have high : b<x := by
    by_contra! bad
    exact out (apAt_fill hp ha hb (by omega) bad (by simpa using dvd_neg.mpr (align a ha)))
  obtain ⟨j,hj⟩ := align _ hb
  have neg : j<0 := by
    by_contra! nonneg
    have := mul_nonneg hd.le nonneg
    omega
  have eq : x+ -d*((-j).toNat:ℤ)=b := by
    rw [Int.toNat_of_nonneg (by omega),neg_mul_neg];omega
  refine ⟨-d,(-j).toNat,.inr rfl,by omega,?_⟩
  rw [eq]
  refine ⟨?_,fun y hy => .inr ⟨by omega,Finset.le_max' P y hy⟩⟩
  intro i hi
  have span : b-a=d*((P.card:ℤ)-1) := apAt_span_eq hp ne
  convert grid (P.card-1-i) (by omega) using 1
  rw [Nat.cast_sub (by omega : i≤P.card-1),Nat.cast_sub (by omega : 1≤P.card),Nat.cast_one]
  linarith only [span]

/-- A step twice the core step reaching the core must start at an
even distance. Every second site before the core is an exterior point. -/
theorem close (hp : MaximalAPCore S P) (atP : APAt d p P)
    (hx : x∈S \ P) (dv : d∣x-p) (touch : (P∩Run S (d*2) x).Nonempty) :
    ∃ (v : ℤ) (u : ℕ), v≠0 ∧ 0<u ∧ u≤(S \ P).card ∧
      x+v*(2*(u:ℤ)-1)∉S ∧ (∀ i : ℕ, i<P.card → x+v*(2*(u:ℤ)+i)∈P) ∧
      (∀ i : ℕ, i<u → x+v*(2*(i:ℤ))∈S \ P) := by
  obtain ⟨z,hz⟩ := touch
  obtain ⟨zp,zr⟩ := Finset.mem_inter.mp hz
  obtain ⟨xs,xp⟩ := Finset.mem_sdiff.mp hx
  have ne : P.Nonempty := ⟨z,zp⟩
  obtain ⟨v,k,sg,pos,core,side⟩ := orient atP ne xp dv
  have hd := atP.1
  have nv : v≠0 := by omega
  have out (i : ℤ) (h : i<k) : x+v*i∉P := by
    intro mem
    rcases side _ mem with u|u
    · linarith only [u.2,mul_lt_mul_of_pos_left h u.1]
    · linarith only [u.2,mul_lt_mul_of_neg_left h u.1]
  have a := core 0 (Finset.card_pos.mpr ne)
  simp only [Nat.cast_zero,mul_zero,add_zero] at a
  have hole := missing hp atP a sg (by
    rw [show x+v*k-v=x+v*((k:ℤ)-1) by ring]
    exact out _ (by omega))
  have run (i : ℕ) (b : 2*i≤k) : x+v*(2*(i:ℤ))∈S := by
    have dp : 0<d*2 := by omega
    apply run_subset S (d*2) x
    apply between (run_at dp xs) (run_mem dp xs) zr
    · have h : 2*(i:ℤ)≤k := by exact_mod_cast b
      rcases side _ zp with u|u
      · left; constructor <;> linarith only [u.2,mul_nonneg u.1.le (show 0≤2*(i:ℤ) by omega),
          mul_le_mul_of_nonneg_left h u.1.le]
      right; constructor <;> linarith only [u.2,mul_nonpos_of_nonpos_of_nonneg u.1.le (show 0≤2*(i:ℤ) by omega),
        mul_le_mul_of_nonpos_left h u.1.le]
    · rw [add_sub_cancel_left]
      rcases sg with s|s <;> subst v
      · exact ⟨i,by ring⟩
      exact ⟨-(i:ℤ),by ring⟩
  let u := k/2
  have eq : (k:ℤ)=2*(u:ℤ) := by
    by_contra fail
    have odd : (k:ℤ)=2*(u:ℤ)+1 := by dsimp [u] at fail ⊢;omega
    exact hole (by rw [odd,show x+v*(2*(u:ℤ)+1)-v=x+v*(2*(u:ℤ)) by ring];exact run u (by omega))
  have before (i : ℕ) (lt : i<u) : x+v*(2*(i:ℤ))∈S \ P :=
    Finset.mem_sdiff.mpr ⟨run i (by omega),out _ (by omega)⟩
  refine ⟨v,u,nv,by omega,?_,?_,?_,before⟩
  · let f := fun i : ℕ => x+v*(2*(i:ℤ))
    have card := Finset.card_le_card_of_injOn f (s:=Finset.range u) (t:=S \ P) (by
      intro i hi
      exact before i (Finset.mem_range.mp hi)) (by
      intro i _ j _ e
      have := mul_left_cancel₀ nv (add_left_cancel e)
      omega)
    simpa using card
  · rw [←eq,mul_sub,mul_one,←add_sub_assoc]
    exact hole
  · intro i hi
    rw [←eq,mul_add,←add_assoc]
    exact core i hi

#print axioms close
end
end JSP233.GapCore
