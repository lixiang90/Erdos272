module

public import Erdos272.Core.N200000.CoreUnionSource200000

@[expose] public section
namespace JSP233.RowSieve
open StarCompletion APGeometry SourceBridge208 IntrinsicTriples208
open IndexedCorePairs200000 ActualCorePairs200000 PrimePairEvents200000
open PairUnionSieve200000 PairEventCount200000 PrimePairResidue200000 CoreUnionSource200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def fee (a q : ℕ) := Weight a q - (a/(2*q)).choose 2
def limit (a : ℕ) := a.choose 2 - Weight a 2 - ∑ q∈(AllPrimes a).erase 2, fee a q

/-- Charge the parity obstruction first. The overlap with every other
prime event contains the forbidden residue for the product modulus. -/
private theorem residual {a q h : ℕ} (odd : ¬2∣h) (hp : q.Prime) (hn : ¬q∣h) (ell : ℤ) :
    (((Finset.range a).powersetCard 2).filter (fun Q => Bad h ell q Q ∧ ¬Bad h ell 2 Q)).card ≤ fee a q := by
  let D (p : ℕ) := ((Finset.range a).powersetCard 2).filter (Bad h ell p)
  have range (p : ℕ) (pos : 0<p) (cop : h.Coprime p) :
      (a/p).choose 2 ≤ (D p).card ∧ (D p).card ≤ Weight a p := by
    obtain ⟨u,_,res⟩ := linear_bad_residue pos (by rw [Int.gcd_natCast_natCast]; exact cop.gcd_eq_one) ell
    let C := ResidueClass200000.Class 0 a p u
    have eq : D p=C.powersetCard 2 := by
      ext Q
      simp only [D,Finset.mem_filter,Finset.mem_powersetCard,Bad,res,C,ResidueClass200000.Class]
      constructor
      · rintro ⟨⟨sub,len⟩,ok⟩
        refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,?_⟩,ok i hi⟩,len⟩
        simpa using sub hi
      · rintro ⟨sub,len⟩
        exact ⟨⟨fun i hi => by simpa using (Finset.mem_filter.mp (sub hi)).1,len⟩,
          fun i hi => (Finset.mem_filter.mp (sub hi)).2⟩
    rw [eq,Finset.card_powersetCard]
    exact ⟨Nat.choose_le_choose 2 (ResidueClass200000.class_card_lower 0 a pos _),
      Nat.choose_le_choose 2 (ResidueClass200000.class_card_upper 0 a pos _)⟩
  have low := (range (2*q) (by have := hp.pos; omega) (((Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm).mul_right
    (hp.coprime_iff_not_dvd.mpr hn).symm)).1
  have high := (range q hp.pos (hp.coprime_iff_not_dvd.mpr hn).symm).2
  have both : D (2*q) ⊆ D q ∩ D 2 := by
    intro Q hQ
    obtain ⟨s,b⟩ := Finset.mem_filter.mp hQ
    have part (p : ℕ) (div : p∣2*q) : Q∈D p := Finset.mem_filter.mpr
      ⟨s,fun i hi => dvd_trans (Int.natCast_dvd_natCast.mpr div) (b i hi)⟩
    exact Finset.mem_inter.mpr ⟨part q (dvd_mul_left ..),part 2 (dvd_mul_right ..)⟩
  have eq : ((Finset.range a).powersetCard 2).filter (fun Q => Bad h ell q Q ∧ ¬Bad h ell 2 Q)
      = D q \ D 2 := by
    ext Q
    simp only [D,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  rw [eq,Finset.card_sdiff]
  have sub := low.trans (Finset.card_le_card both)
  rw [Finset.inter_comm] at sub
  unfold fee
  omega

/-- For an odd denominator the exceptional run and the parity event
overlap in at least choose(floor(b/2),2) pairs. -/
theorem odd_bound {a h l b : ℕ} {ell : ℤ} (odd : ¬2∣h) (len : l+b≤a)
    (cop : Int.gcd (h:ℤ) ell=1) :
    a.choose 2 - Weight a 2 - ((∑ q∈(Primes a h).erase 2, fee a q) + (b.choose 2-(b/2).choose 2)) ≤
    (GoodIndex a h ell (Finset.Ico l (l+b))).card := by
  let J := Finset.Ico l (l+b)
  let U := Finset.range a
  let A := (Primes a h).erase 2
  let D (q : ℕ) := (U.powersetCard 2).filter (fun Q => Bad h ell q Q ∧ ¬Bad h ell 2 Q)
  have cover : Space U J ⊆ (GoodIndex a h ell J ∪ BadEvent U J h ell 2) ∪ A.biUnion D := by
    intro Q hQ
    by_cases even : Bad h ell 2 Q
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hQ,even⟩))
    rcases Finset.mem_union.mp (space_cover (a:=a) cop J hQ) with g|p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ g)
    obtain ⟨q,hq,bad⟩ := Finset.mem_biUnion.mp p
    have hit := (Finset.mem_filter.mp bad).2
    have ne : q≠2 := by rintro rfl; exact even hit
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,Finset.mem_erase.mpr ⟨ne,hq⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hQ).1,hit,even⟩⟩)
  have union : (A.biUnion D).card≤∑ q∈A,fee a q := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨_,hp,hn⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hq).2
    exact residual odd hp hn ell
  have parity : (BadEvent U J h ell 2).card ≤ Weight a 2 - (b/2).choose 2 :=
    (bad_event_interval_bounds len Nat.prime_two odd ell).2
  have sub : J⊆U := fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi).2; omega)
  have bound := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl parity)) union))
  rw [space_card sub] at bound
  have eq : J.card=b := by simp [J]
  have high : (b/2).choose 2 ≤ Weight a 2 := Nat.choose_le_choose 2 (by omega)
  rw [eq,show U.card=a from Finset.card_range a] at bound
  change _ - _ - ((∑ q∈A,fee a q) + _) ≤ (GoodIndex a h ell J).card
  omega

#print axioms odd_bound
end
end JSP233.RowSieve
