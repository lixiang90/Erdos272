module

public import Erdos272.Counting.N7000.TripleBudget

@[expose] public section
namespace JSP233.RowWindow
open StarCompletion APGeometry SourceBridge208 FarCapacity112 MarkedPairCount20258
open scoped Classical BigOperators
set_option autoImplicit false

variable {n a k top d : ℕ} {F A B : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {t u : ℤ}

open DoubleWindow (Pivot)
open TripleWindow (span fine coarse)

def edge (a k : ℕ) := max (2*a) (span a k)

def allowance (a k top : ℕ) :=
  min top (edge a k+k) + min top (edge a k/2+k)*2

private theorem limited {b : ℕ} (law : Legal (Ground n) F) (size : ∀ S∈F,S.card≤top)
    (core : ∀ S∈F,MaximumAPCore S (P S)) (len : ∀S∈F,a+1≤(P S).card)
    (few : ∀ S∈F,(S\P S).card≤k)
    (p : Pivot F A P d t) (g : n≤d*b) (S) (hs : S∈A) : S.card≤min top (b+k) := by
  have h := p.sub hs
  have lo := len S h
  have short := DoubleWindow.single (law.1 S h) (core S h) ⟨_,p.line S hs⟩
    (show (P S).card-1+1≤(P S).card by omega)
  have cmp : (P S).card-1<b := Nat.lt_of_mul_lt_mul_left (short.trans_le g)
  have diff := few S h
  rw [Finset.card_sdiff_of_subset (core S h).1] at diff
  exact le_min (size S h) (by omega)

private theorem cost (law : Legal (Ground n) F) (p : Pivot F A P d t) :
    ∑ S∈A,(S\P S).card ≤ 2*n := by
  simpa only [ground_card] using ResidualPool208.incidence_capacity A (Ground n)
    (fun S => S\P S) 2 (fun S hs => Finset.sdiff_subset.trans (law.1 S (p.sub hs))) (fun x _ => p.cap x)

private theorem small (few : ∀ S∈F,(S\P S).card≤k) (p : Pivot F A P d t) (h : A.card≤top) :
    ∑ S∈A,(S\P S).card≤top*k := by
  apply (Finset.sum_le_sum (fun S hs => few S (p.sub hs))).trans
  simpa only [Finset.sum_const,smul_eq_mul] using Nat.mul_le_mul_right k h

/-- If the two pivot classes lie on different d-lines, every meeting
uses an exterior point. Counting by the member on the other side forces
one of the pivot classes to be small. -/
private theorem separate {v : ℕ} (law : Legal (Ground n) F)
    (size : ∀ S∈A,S.card≤top) (size' : ∀ S∈B,S.card≤v)
    (cap : ∀ x : ℤ,(B.filter (fun T => x∈T\P T)).card≤1)
    (p : Pivot F A P d t) (q : Pivot F B P (2*d) u) (miss : ¬(d:ℤ)∣u-t)
    (ne : ∀S∈A,∀T∈B,S≠T) : A.card≤top+v*2 ∨ B.card≤top+v*2 := by
  let f := fun S T => (S∩(T\P T)).Nonempty
  have count : A.card*B.card≤A.card*(top*1)+B.card*(v*2) := by
    apply rectangle A B f f
    · intro S hs T ht
      obtain ⟨x,hx⟩ := isAP_nonempty (law.2 S (p.sub hs) T (q.sub ht) (ne S hs T ht))
      obtain ⟨xs,xt⟩ := Finset.mem_inter.mp hx
      by_cases a : x∈P S
      · have b : x∉P T := by
          intro hit
          apply miss
          rw [show u-t=(x-t)-(x-u) by ring]
          apply dvd_sub (apAt_dvd_sub (p.line S hs) (p.hit S hs) a)
          have step : (d:ℤ)∣↑(2*d:ℕ) := by exact_mod_cast dvd_mul_left d 2
          exact dvd_trans step (apAt_dvd_sub (q.line T ht) (q.hit T ht) hit)
        exact .inl ⟨x,Finset.mem_inter.mpr ⟨xs,Finset.mem_sdiff.mpr ⟨xt,b⟩⟩⟩
      · exact .inr ⟨x,Finset.mem_inter.mpr ⟨xt,Finset.mem_sdiff.mpr ⟨xs,a⟩⟩⟩
    · exact fun S hs => (hits B S (fun T => T\P T) (fun x _ => cap x)).trans
        (Nat.mul_le_mul_right _ (size S hs))
    · exact fun T ht => (hits A T (fun S => S\P S) (fun x _ => p.cap x)).trans
        (Nat.mul_le_mul_right _ (size' T ht))
  by_contra! big
  rcases le_total A.card B.card with le|le
  · have prod := Nat.mul_lt_mul_of_pos_right big.1 (show 0<B.card by omega)
    nlinarith only [count,prod,Nat.mul_le_mul_right top le]
  · have prod := Nat.mul_lt_mul_of_pos_left big.2 (show 0<A.card by omega)
    nlinarith only [count,prod,Nat.mul_le_mul_right (v*2) le]

theorem paired (law : Legal (Ground n) F) (size : ∀ S∈F,S.card≤top)
    (core : ∀ S∈F,MaximumAPCore S (P S)) (len : ∀S∈F,a+1≤(P S).card)
    (few : ∀ S∈F,(S\P S).card≤k)
    (p : Pivot F A P d t) (q : Pivot F B P (2*d) u) (g : n≤d*span a k)
    (ne : ∀S∈A,∀T∈B,S≠T) :
    (∑ S∈A,(S\P S).card)+(∑ T∈B,(T\P T).card)≤2*n+allowance a k top*k := by
  by_cases align : (d:ℤ)∣u-t
  swap
  · have long : n≤d*edge a k := g.trans (Nat.mul_le_mul_left _ (le_max_right ..))
    have short : n≤2*d*(edge a k/2) := by
      rw [mul_comm 2 d,mul_assoc,show 2*(edge a k/2)=edge a k by unfold edge span; omega]
      exact long
    rcases separate law (limited law size core len few p long) (limited law size core len few q short)
      (fun _ => coarse law core len few q g) p q align ne with h|h
    · exact (Nat.add_le_add (small few p h) (cost law q)).trans_eq (Nat.add_comm ..)
    · exact Nat.add_le_add (cost law p) (small few q h)
  have price (x : ℤ) (_ : x∈Ground n) :
      (A.filter (fun S => x∈S\P S)).card+(B.filter (fun T => x∈T\P T)).card ≤ 2 := by
    rcases (B.filter (fun T => x∈T\P T)).eq_empty_or_nonempty with e|⟨T,hT⟩
    · rw [e,Finset.card_empty,Nat.add_zero]
      exact p.cap x
    obtain ⟨ht,mark⟩ := Finset.mem_filter.mp hT
    exact Nat.add_le_add (fine law core len few p q g ne align T ht mark)
      (coarse law core len few q g)
  rw [ResidualPool208.incidence_identity A (Ground n) (fun S => S\P S)
    (fun S hs => Finset.sdiff_subset.trans (law.1 S (p.sub hs))),
    ResidualPool208.incidence_identity B (Ground n) (fun S => S\P S)
    (fun S hs => Finset.sdiff_subset.trans (law.1 S (q.sub hs))),←Finset.sum_add_distrib]
  exact (Finset.sum_le_sum price).trans (by simp only [Finset.sum_const,smul_eq_mul,ground_card]; omega)

#print axioms paired
end JSP233.RowWindow
