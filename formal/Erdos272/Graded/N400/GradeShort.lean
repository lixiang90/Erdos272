module

public import Erdos272.Graded.N400.GradePosition
public import Erdos272.Graded.N400.GradeEscape
import all Erdos272.Graded.N400.GradeEscape

@[expose] public section
namespace JSP233.GradeShort
open StarCompletion StarResources30 PrivatePairExistence GradePosition GradeEscape
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- x is the actual distance from the root to the nearer endpoint.
The pressure bound first forces x < b*n. On this range the combined
capacity of rooted progressions and long intervals is increasing in x. -/
private theorem compare {n t y x k f a b w l : ℝ}
    (big : 400≤n) (low : l≤n) (pos : 0≤t) (short : t≤a*n)
    (nx : 0≤x) (nk : 0≤k) (width : k=0 ∨ k+x≤w*n)
    (charge : bill n t y (6050/1000))
    (total : n^2/2 ≤ y+7.3*n+t*n-t^2/2+1.644*x*(n-x))
    (sparse : y≤(f+1)*n+k*(k+1)/2)
    (row : a≤1 ∧ 0≤b ∧ b≤w ∧ w≤0.5 ∧
      (f+3)<l*((8*(1-a)^2-16/66)/116-(w-b)^2/2) ∧
      (f+8.6)<l*(0.5-a+a^2/2-1.644*b*(1-b)-(w-b)^2/2))
    (lf : 0≤f) (pl : 0<l) : False := by
  obtain ⟨a1,b0,bw,wh,first,last⟩ := row
  have nn : 0<n := by linarith
  have cmp {p q : ℝ} (hp : 0≤p) (h : p<l*q) : p*n<q*n^2 := by
    have hq : 0≤q := by
      by_contra! neg
      linarith only [hp,h,mul_neg_of_pos_of_neg pl neg]
    linarith only [mul_lt_mul_of_pos_right (h.trans_le (mul_le_mul_of_nonneg_right low hq)) nn]
  have c1 := cmp (by linarith only [lf]) first
  have c2 := cmp (by linarith only [lf]) last
  have square := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr a1) nn.le)
    (show (1-a)*n≤n-t by linarith only [short]) 2
  have pay : (8*(1-a)^2-16/66)/116*n^2≤y+1.75*n := by
    unfold bill at charge
    linarith only [square,charge,big,pos]
  have wn := mul_le_mul_of_nonneg_right wh nn.le
  have kn : k≤0.5*n := by rcases width with h|h <;> linarith
  have gap : (w-b)*n<k := by
    by_contra! small
    linarith only [pay,sparse,kn,c1,pow_le_pow_left₀ nk small 2]
  have small : k+x≤w*n :=
    width.resolve_left (ne_of_gt ((mul_nonneg (sub_nonneg.mpr bw) nn.le).trans_lt gap))
  have cut : x≤b*n := by linarith only [gap,small]
  have increasing : 0≤(1.644-w)*n-1.144*(b*n+x) := by
    linarith only [wn,cut,mul_le_mul_of_nonneg_right bw nn.le,nn]
  have grow := mul_nonneg (sub_nonneg.mpr cut) increasing
  have tri := pow_le_pow_left₀ nk (show k≤w*n-x by linarith only [small]) 2
  linarith only [c2,total,sparse,kn,tri,square,grow,nn]

/-- Count avoiding progressions of length strictly below (1-W/1000)N. -/
noncomputable def below (F : Finset (Finset ℤ)) (c : ℤ) (N W : ℕ) :=
  (escapes F c).filter fun S => 1000*S.card+W*N<1000*N

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

private theorem count {W : ℕ} {T : Finset ℤ} {a b l f : ℝ}
    (lo : 400≤N) (hi : N≤698) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card) (ht : T∈Avoiders F c)
    (small : 1000*T.card≤615*N)
    (few : ((CrookedMembers F).filter (fun S => c∉S)).card<GradeOmitted.factor N*N)
    (sw : W≤498) (low : l≤N) (tiny : (T.card:ℝ)≤a*N)
    (fe : (GradeOmitted.factor N:ℝ)≤f) (pl : 0<l)
    (ok : let w := (W:ℝ)/1000
          a≤1 ∧ 0≤b ∧ b≤w ∧ w≤0.5 ∧
          (f+3)<l*((8*(1-a)^2-16/66)/116-(w-b)^2/2) ∧
          (f+8.6)<l*(0.5-a+a^2/2-1.644*b*(1-b)-(w-b)^2/2)) :
    N<(below F c N W).card := by
  by_contra! lack
  let E := (CrookedMembers F).filter fun S => c∉S
  let K := (CommonKernel (Ground N) F c).card
  let J := (escapes F c).filter fun S => ¬1000*S.card+W*N<1000*N
  let k := W*N/1000-edge N c
  have inc : E⊆Avoiders F c := fun S hs => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1,(Finset.mem_filter.mp hs).2⟩
  have sub := inc.trans (Finset.filter_subset _ _)
  have legal : Legal (Ground N) E := ⟨fun S hs => law.1 S (sub hs),
    fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
  have part : (escapes F c).card+E.card=(Avoiders F c).card := by
    have eq : E=(Avoiders F c).filter fun S => ¬IsAP S := by
      ext S; simp only [E,Avoiders,CrookedMembers,Finset.mem_filter]; tauto
    rw [eq]
    exact Finset.card_filter_add_card_filter_not _
  have pieces : (below F c N W).card+J.card=(escapes F c).card :=
    Finset.card_filter_add_card_filter_not _
  have ker : E.card+K≤N ∨ K≤1 := GradeEscape.kernel legal
    (fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2) inc ht (by omega)
  have dk : E.card+K≤GradeOmitted.factor N*N := by
    have fac := Nat.mul_le_mul_right N (show 1≤GradeOmitted.factor N by
      unfold GradeOmitted.factor; split_ifs <;> omega)
    change E.card<_ at few
    omega
  have data {S} (hs : S∈J) : S∈F ∧ c∉S ∧ IsAP S := by
    obtain ⟨h,ap⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
    exact ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2,ap⟩
  have tr : 2*J.card≤k*(k+1) := triangle lo hc sw (fun S hs => law.1 S (data hs).1)
    (fun S hs => (data hs).2.2) (fun S hs => (data hs).2.1)
    (fun S hs => le_of_not_gt (Finset.mem_filter.mp hs).2)
  have harm := Dual1310Harmonic.bound 236 6050 (show (N-1)/3≤236 by omega) (by decide +kernel)
  have price := GradeEscape.lower (by omega) hc law ht (by omega)
  have root := rooted (F:=APLarge (RootPart F c)) lo hi hc
    (fun S hs => law.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
    (fun _ hs => (Finset.mem_filter.mp hs).2.1)
    (fun _ hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
    (fun _ hs => (Finset.mem_filter.mp hs).2.2)
  apply compare (x:=edge N c) (k:=k) (by exact_mod_cast lo : (400:ℝ)≤N) low
    (Nat.cast_nonneg T.card) tiny (Nat.cast_nonneg _) (Nat.cast_nonneg _) _
    (pressure (by omega) hi hc law bad ht (by omega) harm) _ _ ok ((Nat.cast_nonneg _).trans fe) pl
  · by_cases zero : k=0
    · left; exact_mod_cast zero
    right
    have ks : 1000*(k+edge N c)≤W*N := by unfold k at *; omega
    linarith only [show (1000:ℝ)*(k+edge N c)≤(W:ℝ)*N by exact_mod_cast ks]
  · have near : 4*(N.choose 2:ℝ)+N+4≤4*F.card := by
      exact_mod_cast (show 4*N.choose 2+N+4≤4*F.card by unfold B at bad; omega)
    rw [Nat.cast_choose_two] at near
    unfold ShortTransversal20258.rootPrice at price
    linarith only [near,price,root,Nat.cast_nonneg (α:=ℝ) T.card,
      show ((N-1:ℕ):ℝ)≤N by exact_mod_cast Nat.sub_le N 1]
  · have cap : 2*((Avoiders F c).card+K)≤2*(GradeOmitted.factor N+1)*N+k*(k+1) := by
      rw [Nat.mul_assoc 2 _ N,Nat.add_mul,Nat.one_mul]; omega
    have h : (2:ℝ)*((Avoiders F c).card+(K:ℝ))≤2*((GradeOmitted.factor N:ℝ)+1)*N+k*(k+1:ℝ) :=
      by exact_mod_cast cap
    unfold K at h
    linarith only [h,mul_le_mul_of_nonneg_right fe (Nat.cast_nonneg (α:=ℝ) N)]

def limit (n : ℕ) :=
  if n<414 then 100 else if n<426 then 130 else if n<460 then 150
  else if n<580 then 170 else if n<647 then 200 else 210

def nearHalf (n : ℕ) :=
  if n<460 then 95 else if n<580 then 110 else if n<647 then 130 else 140

/-- A short omitter of either type forces more than N short avoiding
progressions. Only the lower endpoint of each ground range is needed. -/
theorem many (lo : 400≤N) (hi : N≤698) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card)
    (few : ((CrookedMembers F).filter (fun S => c∉S)).card<GradeOmitted.factor N*N)
    (T) (ht : T∈Avoiders F c) :
    (1000*T.card≤limit N*N → N<(below F c N 410).card) ∧
    (426≤N → 1000*T.card≤nearHalf N*N → N<(below F c N 498).card) := by
  have row {W A L e : ℕ} (b : ℝ)
      (sw : W≤498) (low : L≤N) (pl : 0<L) (fe : GradeOmitted.factor N≤e)
      (tiny : 1000*T.card≤A*N) (small : A≤615)
      (ok : let w := (W:ℝ)/1000
            let a := (A:ℝ)/1000
            a≤1 ∧ 0≤b ∧ b≤w ∧ w≤0.5 ∧
            (e:ℝ)+3<L*((8*(1-a)^2-16/66)/116-(w-b)^2/2) ∧
            (e:ℝ)+8.6<L*(0.5-a+a^2/2-1.644*b*(1-b)-(w-b)^2/2)) :
      N<(below F c N W).card := by
    exact count lo hi hc law bad ht (tiny.trans (Nat.mul_le_mul_right _ small)) few sw
      (by exact_mod_cast low : (L:ℝ)≤N)
      (by linarith only [show (1000:ℝ)*T.card≤(A:ℝ)*N by exact_mod_cast tiny])
      (by exact_mod_cast fe) (by exact_mod_cast pl) ok
  constructor
  · intro t
    unfold limit at t
    split_ifs at t
    · exact row (L:=400) (e:=15) 0.288 (by decide) (by omega) (by decide)
        (by unfold GradeOmitted.factor; split_ifs; omega) t (by decide) (by norm_num)
    · exact row (L:=414) (e:=12) 0.258 (by decide) (by omega) (by decide)
        (by unfold GradeOmitted.factor; split_ifs; omega) t (by decide) (by norm_num)
    · exact row (L:=426) (e:=11) 0.240 (by decide) (by omega) (by decide)
        (by unfold GradeOmitted.factor; split_ifs; omega) t (by decide) (by norm_num)
    · exact row (L:=460) (e:=10) 0.225 (by decide) (by omega) (by decide)
        (by unfold GradeOmitted.factor; split_ifs; omega) t (by decide) (by norm_num)
    · exact row (L:=580) (e:=9) 0.205 (by decide) (by omega) (by decide)
        (by unfold GradeOmitted.factor; split_ifs; omega) t (by decide) (by norm_num)
    · exact row (L:=647) (e:=9) 0.199 (by decide) (by omega) (by decide)
        (by unfold GradeOmitted.factor; split_ifs; omega) t (by decide) (by norm_num)
  intro h t
  unfold nearHalf at t
  split_ifs at t
  · exact row (L:=426) (e:=11) 0.295 (by decide) (by omega) (by decide)
      (by unfold GradeOmitted.factor; split_ifs <;> omega) t (by decide) (by norm_num)
  · exact row (L:=460) (e:=10) 0.280 (by decide) (by omega) (by decide)
      (by unfold GradeOmitted.factor; split_ifs <;> omega) t (by decide) (by norm_num)
  · exact row (L:=580) (e:=9) 0.263 (by decide) (by omega) (by decide)
      (by unfold GradeOmitted.factor; split_ifs <;> omega) t (by decide) (by norm_num)
  · exact row (L:=647) (e:=9) 0.255 (by decide) (by omega) (by decide)
      (by unfold GradeOmitted.factor; split_ifs <;> omega) t (by decide) (by norm_num)

end JSP233.GradeShort
