module

/- Attributed higher-client port of BatchIdentityMinusInvariantWork; original guarded source
SHA256 bac04bc22d9436a582e5c633b947c06ef29c65e81d39c4f23dd36e24e0e88d7c. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusEntryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusCalls NLAFFTClientBatchIdentityMinusMetadata
open NLAFFTClientBatchIdentityMinusEntry NLAReferenceCauchyPencilEntry

structure Invariant (initial : MachineState) (N k T A rank : ℕ) (s : MachineState) : Prop where
  words : ∀r, r < k → ∀c, c < k → ∀j, j < N →
    readComplex s.memory T (matrixEntryIndex k r c j)=
      if r*k+c < rank then (if r=c then 1 else 0)-
        readComplex initial.memory T (matrixEntryIndex k r c j)
      else readComplex initial.memory T (matrixEntryIndex k r c j)
  memory : ∀x,(x < T ∨ T+2*N*k*k≤x) ∧ (x < A ∨ A+2*N≤x) →
    s.memory x=initial.memory x
  indices : ∀i,47900≤ i → s.indices i=initial.indices i
  reals : ∀i,32≤ i → s.registers i=initial.registers i

theorem invariant_initial (N k T A : ℕ) (s : MachineState) : Invariant s N k T A 0 s := by
  constructor
  · intro r hr c hc j hj;simp
  · intro x hx;rfl
  · intro i hi;rfl
  · intro i hi;rfl

theorem invariant_transfer (initial : MachineState) (N k T A rank : ℕ)
    (s t : MachineState) (h : Invariant initial N k T A rank s) (hm : t.memory=s.memory)
    (hi : ∀i,47900≤ i → t.indices i=s.indices i)
    (hr : ∀i,32≤ i → t.registers i=s.registers i) :
    Invariant initial N k T A rank t := by
  constructor
  · simpa only [hm] using h.words
  · simpa only [hm] using h.memory
  · intro i hri;exact (hi i hri).trans (h.indices i hri)
  · intro i hri;exact (hr i hri).trans (h.reals i hri)

theorem invariant_prepared (initial : MachineState) (N k T A rank b next : ℕ)
    (s : MachineState) (h : Invariant initial N k T A rank s)
    (xs : List NLANaturalIndexCode.Assignment)
    (hx : xs=headerAssignments ∨ xs=rowAssignments ∨ xs=gatherAssignments ∨
      xs=writerAssignments ∨ xs=columnAssignments ∨ xs=nextRowAssignments ∨ xs=returnAssignments) :
    Invariant initial N k T A rank (prepared b next xs s) := by
  exact invariant_transfer initial N k T A rank s _ h (prepared_memory b next xs s)
    (setting_high b next xs s hx) (fun _ _=>congrFun (prepared_reals b next xs s) _)

theorem invariant_entry (initial : MachineState) (N k T A row col ticks : ℕ)
    (s t : MachineState) (h : Invariant initial N k T A (row*k+col) s)
    (hE : EntryOutput N k T A row col ticks s t) (hr : row < k) (hc : col < k) :
    Invariant initial N k T A (row*k+col+1) t := by
  constructor
  · intro r hkr c hkc j hj
    by_cases he : r*k+c=row*k+col
    · obtain ⟨her,hec⟩:=NLAOrdinaryRectangularProductWords.flatten_injective k row col r c hkc hc he
      subst r
      subst c
      have hOld : readComplex s.memory T (matrixEntryIndex k row col j)=
          readComplex initial.memory T (matrixEntryIndex k row col j) := by
        simpa using h.words row hr col hc j hj
      have hv:=hE.values j hj
      rw [hOld] at hv
      simpa using hv
    · rw [hE.other r hkr c hkc he j hj,h.words r hkr c hkc j hj]
      have hiff : (r*k+c < row*k+col+1) ↔ r*k+c < row*k+col := by omega
      simp only [hiff]
  · intro x hx;exact (hE.memory x hx).trans (h.memory x hx)
  · intro i hri;exact (hE.indices i hri).trans (h.indices i hri)
  · intro i hri;exact (hE.reals i hri).trans (h.reals i hri)

end NLAFFTClientBatchIdentityMinusInvariant
