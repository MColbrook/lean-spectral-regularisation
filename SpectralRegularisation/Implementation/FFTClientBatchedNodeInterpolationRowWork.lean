module

/- Attributed source port of BatchedNodeInterpolationRowWork; original pinned source SHA256 2ef135ffac8d522e026c54e55e2ba9d9abe9f70817b74e62fb32df9582cb9c95. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationControlWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeInterpolationRow
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedNodeInterpolationProgram NLAFFTClientBatchedNodeInterpolationInvariant NLAFFTClientBatchedNodeInterpolationControl
open NLAFFTClientPolynomialCoefficientArrayView

theorem row_execute (K rows n nodes valuesSource output arena row : ℕ) (hK : 32 ≤ K) (hr : row<rows)
    (points values : ℕ → ℂ) (hDistinct : Set.InjOn points (↑(Finset.range n)))
    (s : MachineState) (hp : s.pc=address K 2) (hc : Cached rows n nodes valuesSource output arena row s)
    (hNodeBefore : nodes+2*n ≤ output) (hValuesBefore : valuesSource+rows*(2*n) ≤ output)
    (hOutputBefore : output+rows*(2*n) ≤ arena)
    (hPoints : ∀ i<n,NLAPolynomialDegree.readComplex s.memory nodes i=points i)
    (hValues : ∀ i<n,NLAPolynomialDegree.readComplex s.memory (valuesSource+row*(2*n)) i=values i) :
    ∃ ticks t,execute (batchProgram K) ticks s=some t ∧ t.pc=address K 4 ∧
      ticks ≤ NLAFFTClientBatchedNodeInterpolationExecution.rowClock K n+7 ∧
      Cached rows n nodes valuesSource output arena row t ∧
      rowPolynomial t.memory (output+row*(2*n)) n 0=NLAPolynomialInterpolationAlgebra.interpolant n points values ∧
      (∀ z,(z<output+row*(2*n) ∨ output+row*(2*n)+2*n ≤ z) →
        (z<arena ∨ NLAFFTClientPolynomialInterpolationLayout.endAddress K n arena ≤ z) → t.memory z=s.memory z) ∧
      (∀ i,34700 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  let a:=run rowAssignments initial
  let ready:=callResult K 2 3 a
  obtain ⟨ea,ha,_⟩:=program_correct rowAssignments initial rfl
  have eSetup:=execute_call K 2 3 (program rowAssignments) (by decide) rfl s a hp rowAssignments.length ea ha
  obtain ⟨a0,a15,a16,a17,a18⟩:=row_ready rows n nodes valuesSource output arena row s hc
  have hValueEnd:=source_row_before_output rows n valuesSource output row hr hValuesBefore
  have hOutEnd:=output_row_before_arena rows n output arena row hr hOutputBefore
  have hi0 : Cached rows n nodes valuesSource output arena row initial:=
    cached_transfer rows n nodes valuesSource output arena row s initial hc (fun _ _=>rfl)
  have cacheA : Cached rows n nodes valuesSource output arena row a:=row_cached _ _ _ _ _ _ _ initial hi0
  have cacheReady : Cached rows n nodes valuesSource output arena row ready:=
    cached_transfer rows n nodes valuesSource output arena row a ready cacheA (fun _ _=>rfl)
  obtain ⟨tb,b,eb,hb,cb,b0,b15,b16,poly,mb,ib,rb⟩:=NLAFFTClientBatchedNodeInterpolationExecution.rowProgram_correct K n nodes
    (valuesSource+row*(2*n)) (output+row*(2*n)) arena hK points values hDistinct {ready with pc:=0}
      rfl a0 a15 a16 a17 a18 (by omega) (by omega) hOutEnd
        (by simpa only [ready,callResult,relocateState,a,initial,run_memory] using hPoints)
          (by simpa only [ready,callResult,relocateState,a,initial,run_memory] using hValues)
  have eRow:=execute_call K 3 4 (NLAFFTClientBatchedNodeInterpolationExecution.rowProgram K) (by decide) rfl ready b rfl tb eb hb
  have eAll : execute (batchProgram K) (rowAssignments.length+1+(tb+1)) s=some (callResult K 3 4 b) := by
    rw [execute_add,eSetup,Option.bind_some]
    exact eRow
  have hReadyIndex (i : ℕ) (hi : 34500 ≤ i) : ready.indices i=s.indices i := by
    change (run rowAssignments initial).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hd : ∀ a∈rowAssignments,destination a<34500:=by simp [rowAssignments,destination]
    have he:=hd a ha
    omega
  have cacheB : Cached rows n nodes valuesSource output arena row b:=
    cached_transfer rows n nodes valuesSource output arena row ready b cacheReady (fun i hi=>ib i (by omega))
  refine ⟨rowAssignments.length+1+(tb+1),callResult K 3 4 b,eAll,rfl,?_,
    cached_transfer rows n nodes valuesSource output arena row b _ cacheB (fun _ _=>rfl),poly,?_,?_,?_⟩
  · simp only [rowAssignments,List.length_cons,List.length_nil]
    omega
  · intro z hz hs
    exact (mb z hz hs).trans (congrFun (run_memory rowAssignments initial) z)
  · intro i hi
    exact (ib i (by omega)).trans (hReadyIndex i (by omega))
  · intro i hi
    exact (rb i hi).trans (congrFun (run_reals rowAssignments initial) i)

end NLAFFTClientBatchedNodeInterpolationRow
