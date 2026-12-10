module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQuerySmallFramesWork; original source SHA256
d822af2c22229f817932cd4bedf2a4cade674cb07066894c62eac888a3bd1fc4. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQuerySmallCallsWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQuerySmallFrames
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames
open NLAFFTClientResolventQuerySmallProgram NLAFFTClientResolventQuerySmallCalls

theorem tableEnd_gap (radix n k count B : ℕ) :
    productEnd n k B+2*(count+1)*k*k≤ tableEnd radix n k count B := by
  have h : productEnd n k B+2*(count+1)*k*k≤
      scratch n k count (productEnd n k B) := by
    unfold scratch gatherRight gatherLeft evaluationBase p0Base matrixGapEnd samples
    nlinarith
  exact h.trans (scalar_finalEnd_ge radix n count _)

theorem p0_preserved (n k count T A : ℕ) (memory original : ℕ→ℝ)
    (hA : p0Base n k count T+2*count≤ A)
    (hm : ∀x,(x<T ∨ T+2*count*k*k≤ x) ∧
      (x<A ∨ A+2*count≤ x) → memory x=original x)
    (j : ℕ) (hj : j<count) :
    readComplex memory (p0Base n k count T) j=
      readComplex original (p0Base n k count T) j := by
  have hgap : T+2*count*k*k≤ p0Base n k count T := by
    unfold p0Base matrixGapEnd samples
    nlinarith
  apply Complex.ext
  · exact hm (p0Base n k count T+2*j) ⟨Or.inr (by omega),Or.inl (by omega)⟩
  · exact hm (p0Base n k count T+2*j+1) ⟨Or.inr (by omega),Or.inl (by omega)⟩

theorem batch_arguments (onLeft : Bool) (radix N k T A E : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hk : s.indices 1=k) (hT : s.indices 15=T)
    (hA : s.indices 17=A) (hE : s.indices 16=E) :
    let t:=prepared onLeft radix 1 2 batchAssignments s
    t.indices 47800=N ∧ t.indices 47801=k ∧ t.indices 47802=T ∧
    t.indices 47803=A ∧ t.indices 48100=E ∧ t.indices 48190=0 := by
  simp [prepared_index,batchAssignments,run,applyAssignment,value,destination,
    hN,hk,hT,hA,hE]

theorem setting_high (onLeft : Bool) (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=batchAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 48200≤ i) :
    (prepared onLeft radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a < 48200 := by
    rcases hx with rfl|rfl <;> simp [batchAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem return_indices (onLeft : Bool) (radix E : ℕ) (s : MachineState)
    (hE : s.indices 48100=E) (hZero : s.indices 48190=0) :
    let t:=prepared onLeft radix 3 4 returnAssignments s
    t.indices 16=E ∧ (∀i,i≠16 → t.indices i=s.indices i) := by
  constructor
  · simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,hE,hZero]
  · intro i hi
    apply prepared_high
    simp [returnAssignments,destination,hi]

theorem prepared_pc (onLeft : Bool) (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared onLeft radix b next xs s).pc=address onLeft radix next := rfl

end NLAFFTClientResolventQuerySmallFrames
