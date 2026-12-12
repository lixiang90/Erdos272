module

public import Erdos272.Counting.N8000.DoubleSites

@[expose] public section
namespace JSP233.DoubleWindow
open StarCompletion APGeometry SourceBridge208 FarCapacity112 MarkedPairCount20258
open scoped Classical BigOperators
set_option autoImplicit false

variable {n a k top d : ℕ} {F A B : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {t u : ℤ}

structure Pivot (F A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ)
    (d : ℕ) (t : ℤ) : Prop where
  sub : A⊆F
  line : ∀ S∈A,APAt (d:ℤ) t (P S)
  hit : ∀ S∈A,t∈P S
  cap : ∀ x,(A.filter (fun S => x∈S\P S)).card≤2

private theorem cost (law : Legal (Ground n) F) (p : Pivot F A P d t) :
    ∑ S∈A,(S\P S).card ≤ 2*n := by
  simpa only [ground_card] using ResidualPool208.incidence_capacity A (Ground n)
    (fun S => S\P S) 2 (fun S hs => Finset.sdiff_subset.trans (law.1 S (p.sub hs))) (fun x _ => p.cap x)

private theorem small (few : ∀ S∈F,(S\P S).card≤k) (p : Pivot F A P d t) (h : A.card≤4*top) :
    ∑ S∈A,(S\P S).card≤4*top*k := by
  apply (Finset.sum_le_sum (fun S hs => few S (p.sub hs))).trans
  simpa only [Finset.sum_const,smul_eq_mul] using Nat.mul_le_mul_right k h

/-- If the two pivot classes lie on different d-lines, every meeting
uses an exterior point. Counting by the member on the other side forces
one of the pivot classes to be small. -/
private theorem separate (law : Legal (Ground n) F) (size : ∀ S∈F,S.card≤top)
    (p : Pivot F A P d t) (q : Pivot F B P (2*d) u) (miss : ¬(d:ℤ)∣u-t)
    (ne : ∀S∈A,∀T∈B,S≠T) : A.card≤4*top ∨ B.card≤4*top := by
  let f := fun S T => (S∩(T\P T)).Nonempty
  have count : A.card*B.card≤A.card*(top*2)+B.card*(top*2) := by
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
    · exact fun S hs => (hits B S (fun T => T\P T) (fun x _ => q.cap x)).trans
        (Nat.mul_le_mul_right _ (size S (p.sub hs)))
    · exact fun T ht => (hits A T (fun S => S\P S) (fun x _ => p.cap x)).trans
        (Nat.mul_le_mul_right _ (size T (q.sub ht)))
  by_contra! big
  have pa := Nat.mul_lt_mul_of_pos_left big.2 (show 0<A.card by omega)
  have pb := Nat.mul_lt_mul_of_pos_right big.1 (show 0<B.card by omega)
  nlinarith only [count,pa,pb]

theorem paired (law : Legal (Ground n) F) (size : ∀ S∈F,S.card≤top)
    (core : ∀ S∈F,MaximumAPCore S (P S)) (len : ∀S∈F,a+1≤(P S).card)
    (few : ∀ S∈F,(S\P S).card≤k)
    (p : Pivot F A P d t) (q : Pivot F B P (2*d) u) (g : n≤d*span a k)
    (ne : ∀S∈A,∀T∈B,S≠T) :
    (∑ S∈A,(S\P S).card)+(∑ T∈B,(T\P T).card)≤2*n+4*top*k := by
  by_cases align : (d:ℤ)∣u-t
  swap
  · rcases separate law size p q align ne with h|h
    · exact (Nat.add_le_add (small few p h) (cost law q)).trans_eq (Nat.add_comm ..)
    · exact Nat.add_le_add (cost law p) (small few q h)
  have price (x : ℤ) (_ : x∈Ground n) :
      (A.filter (fun S => x∈S\P S)).card+(B.filter (fun T => x∈T\P T)).card ≤ 2 := by
    rcases (A.filter (fun S => x∈S\P S)).eq_empty_or_nonempty with e|⟨S,hs⟩
    · rw [e,Finset.card_empty,Nat.zero_add]
      exact q.cap x
    obtain ⟨s,h⟩ := Finset.mem_filter.mp hs
    have empty : B.filter (fun T => x∈T\P T)=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro T ht
      obtain ⟨r,m⟩ := Finset.mem_filter.mp ht
      exact exclude law (p.sub s) (q.sub r) (ne S s T r) (core T (q.sub r)) (core S (p.sub s)).1
        (p.line S s) (q.line T r) (p.hit S s) (q.hit T r) align g (len S (p.sub s))
        (len T (q.sub r)) (few T (q.sub r)) (Finset.mem_sdiff.mp h).1 m
    rw [empty,Finset.card_empty,Nat.add_zero]
    exact p.cap x
  rw [ResidualPool208.incidence_identity A (Ground n) (fun S => S\P S)
    (fun S hs => Finset.sdiff_subset.trans (law.1 S (p.sub hs))),
    ResidualPool208.incidence_identity B (Ground n) (fun S => S\P S)
    (fun S hs => Finset.sdiff_subset.trans (law.1 S (q.sub hs))),←Finset.sum_add_distrib]
  exact (Finset.sum_le_sum price).trans (by simp only [Finset.sum_const,smul_eq_mul,ground_card]; omega)

#print axioms paired
end JSP233.DoubleWindow
