module

public import Erdos272.Counting.N2300.ClippedMiddle
public import Erdos272.Resources.CovarianceFamily214

@[expose] public section
namespace JSP233.ClippedMiddle
open CovarianceFamily214
open StarCompletion APGeometry HarmonicAbel29 APPrepare49 PreparedClasses50
open PreparedWitness48 RestrictedWitness44 MiddleCoordinates51 LongTerminal35 DenseDeletion40
open PrivatePairExistence ActualPreparation208 ActualExterior208 LocalRecovery208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
theorem actual_prepared_middle_local {N c L R : ℕ} {G : Finset (Finset ℤ)}
    {P : Finset ℤ} (x p : Finset ℤ → ℤ)
    (hL : 1≤L) (hhigh : N≤720896) (hcL : c≤L) (hLR : L≤R) (hRN : R≤N)
    (hG : Legal (Ground N) G) (hroot : ∀S∈G,¬IsAP S→(c : ℤ)∈S)
    (hP : P∈G) (hLP : ∀z∈P,(L : ℤ)≤z)
    (hW : ∀S∈PreparedCrooked G c L,
      IntrinsicPair c S {x S,p S} ∧ x S<p S ∧ (L : ℤ)<p S) :
    ((CM (PreparedCrooked G c L) p R).card : ℝ)+(EM (PreparedAP G c L) c R).card+
      ((R : ℝ)+(129/200)*L)*(N-R)+(3/25)*L*((L:ℝ)-c)+c*(Harmonic c/2-1) ≤
      (N : ℝ)^2/2-RawEndpoint115.ProfileDeficit L (N-R)+MiddleCost L := by
  obtain ⟨e,he,hcount⟩ := MiddleJoint51.actual_prepared_middle_resource_sum x p hG hcL hLR hRN
    hroot hP hLP hW
  have hm := resource hL hcL hLR hRN hhigh e he
  have hc : ((CM (PreparedCrooked G c L) p R).card : ℝ)+(EM (PreparedAP G c L) c R).card ≤
      ((∑d∈Finset.Icc 1 N,
        MiddleJoint51.ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d) : ℕ) : ℝ) := by
    exact_mod_cast hcount
  dsimp only [MiddleCost]
  linarith only [hm,hc]

#print axioms actual_prepared_middle_local
end
end JSP233.ClippedMiddle
