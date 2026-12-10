module

/- Attributed higher-client port of ReferenceCauchyPencilKSMatrixFramesWork; original
guarded source SHA256 2a89e1892172f22b53f78caf28bfb4a9929caee89a7e122f99907204b32ce6c2.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixCallsWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilKSMatrixFrames
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAReferenceCauchyPencilLayout NLAFFTClientReferenceCauchyPencilKTableFrames
open NLAFFTClientReferenceCauchyPencilKSMatrixProgram NLAFFTClientReferenceCauchyPencilKSMatrixCalls

theorem tableEnd_gap (radix n k B : ℕ) :
    productEnd n k B+2*(samples n+1)*k*k≤tableEnd radix n k B := by
  have h:=scalar_finalEnd_ge radix n (scratch n k (productEnd n k B))
  unfold tableEnd
  have hh : productEnd n k B+2*(samples n+1)*k*k≤
      scratch n k (productEnd n k B) := by
    unfold scratch gatherRight gatherLeft evaluationBase p0Base matrixGapEnd
    try simp only [Nat.mul_assoc]
    omega
  exact hh.trans h

theorem p0End_before_tableEnd (radix n k B : ℕ) :
    p0Base n k (productEnd n k B)+2*samples n≤tableEnd radix n k B := by
  have h:=scalar_finalEnd_ge radix n (scratch n k (productEnd n k B))
  unfold tableEnd
  have hh : p0Base n k (productEnd n k B)+2*samples n≤
      scratch n k (productEnd n k B) := by
    unfold scratch gatherRight gatherLeft evaluationBase
    try simp only [Nat.mul_assoc]
    omega
  exact hh.trans h

theorem p0_preserved (n k T A : ℕ) (memory original : ℕ→ℝ)
    (hA : p0Base n k T+2*samples n≤A)
    (hm : ∀x,(x < T ∨ T+2*samples n*k*k≤x) ∧
      (x < A ∨ A+2*samples n≤x) → memory x=original x)
    (j : ℕ) (hj : j < samples n) :
    readComplex memory (p0Base n k T) j=readComplex original (p0Base n k T) j := by
  have hTable:=complete_matrices_before_values n k T
  apply Complex.ext
  · exact hm _ ⟨Or.inr (by nlinarith),Or.inl (by omega)⟩
  · exact hm _ ⟨Or.inr (by nlinarith),Or.inl (by omega)⟩

theorem batch_arguments (radix N k T A E : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hk : s.indices 1=k) (hT : s.indices 15=T)
    (hA : s.indices 17=A) (hE : s.indices 16=E) :
    let t:=prepared radix 1 2 batchAssignments s
    t.indices 47800=N ∧ t.indices 47801=k ∧ t.indices 47802=T ∧
    t.indices 47803=A ∧ t.indices 48100=E ∧ t.indices 48190=0 := by
  simp [prepared_index,batchAssignments,run,applyAssignment,value,destination,
    hN,hk,hT,hA,hE]

theorem setting_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=batchAssignments ∨ xs=returnAssignments)
    (i : ℕ) (hi : 48200≤ i) :
    (prepared radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a < 48200 := by
    rcases hx with rfl|rfl <;> simp [batchAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem return_indices (radix E : ℕ) (s : MachineState)
    (hE : s.indices 48100=E) (hZero : s.indices 48190=0) :
    let t:=prepared radix 3 4 returnAssignments s
    t.indices 16=E ∧ (∀i,i≠16 → t.indices i=s.indices i) := by
  constructor
  · simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,hE,hZero]
  · intro i hi
    apply prepared_high
    simp [returnAssignments,destination,hi]

theorem prepared_pc (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix b next xs s).pc=address radix next := rfl

end NLAFFTClientReferenceCauchyPencilKSMatrixFrames
