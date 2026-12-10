module

/- Attributed source port of BatchedRowReverseCopyWork; original pinned source SHA256 ead9445248b549162c14b2f80724923f8ae04d633f341bf4fc375f262c31b3ab. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedRowReverseControlWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedRowReverseCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedRowReverseProgram NLAFFTClientBatchedRowReverseData NLAFFTClientBatchedRowReverseControl
open NLAFFTClientPolynomialCoefficientArrayView NLAPolynomialDegree

theorem read_row_address (memory : ℕ → ℝ) (base count row i : ℕ) :
    readComplex memory (base+row*(2*count)) i=readComplex memory base (row*count+i) := by
  apply Complex.ext <;> dsimp only [readComplex] <;> congr 1 <;> ring

theorem read_row (memory : ℕ → ℝ) (source count row i : ℕ) (hi : i<count) :
    readComplex memory (source+row*(2*count)) i=(rowPolynomial memory source count row).coeff i := by
  rw [row_coefficient memory source count row i hi]
  apply Complex.ext <;> dsimp only [readComplex] <;> congr 1 <;> ring

theorem reverse_execute (rows count source output row : ℕ) (s : MachineState) (hr : row<rows)
    (hSeparate : source+rows*(2*count) ≤ output ∨ output+rows*(2*count) ≤ source)
    (hpc : s.pc=address 2) (hc : Cached rows count source output row s) :
    ∃ ticks t,execute rowReverseProgram ticks s=some t ∧ t.pc=address 4 ∧
      ticks ≤ 11*count+12 ∧ Cached rows count source output row t ∧
      (∀ i<count,readComplex t.memory (output+row*(2*count)) i=
        ((rowPolynomial s.memory source count row).reflect (count-1)).coeff i) ∧
      (∀ z,z<output+row*(2*count) ∨ output+row*(2*count)+2*count ≤ z → t.memory z=s.memory z) ∧
      (∀ i,28160 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let u:=run copyAssignments {s with pc:=0}
  let ready:=callResult 2 3 u
  obtain ⟨he,hh,_hp⟩:=program_correct copyAssignments {s with pc:=0} rfl
  have hSetup:=execute_call 2 3 (program copyAssignments) (by decide) rfl s u hpc copyAssignments.length he hh
  have hReady : ready.indices 0=count ∧ ready.indices 15=source+row*(2*count) ∧
      ready.indices 16=output+row*(2*count) := reverse_ready rows count source output row s hc
  have hMemory : ready.memory=s.memory := run_memory copyAssignments {s with pc:=0}
  have hHigh (i : ℕ) (hi : 28140 ≤ i) : ready.indices i=s.indices i := by
    change (run copyAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    intro a ha
    simp only [copyAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp only [destination] <;> omega
  have hEnd:=row_end_le rows count row hr
  have hd : Disjoint (Set.Ico (source+row*(2*count)) (source+row*(2*count)+2*count))
      (Set.Ico (output+row*(2*count)) (output+row*(2*count)+2*count)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx0:=hx.1
    have hx1:=hx.2
    have hy0:=hy.1
    have hy1:=hy.2
    rcases hSeparate with h|h <;> omega
  obtain ⟨v,hec,hhc,_pc,out⟩:=NLAPolynomialReverseMachine.reverseProgram_correct
    count (source+row*(2*count)) (output+row*(2*count))
      (rowPolynomial s.memory source count row) {ready with pc:=0} hd rfl
      hReady.1 hReady.2.1 hReady.2.2 (by
        intro i hi
        change readComplex ready.memory (source+row*(2*count)) i=_
        rw [hMemory]
        exact read_row s.memory source count row i hi)
  have hCall:=execute_call 3 4 NLAPolynomialReverseMachine.reverseProgram (by decide) rfl
    ready v rfl (11*count+7) hec hhc
  have hExec : execute rowReverseProgram (copyAssignments.length+1+((11*count+7)+1)) s=
      some (callResult 3 4 v) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨copyAssignments.length+1+((11*count+7)+1),callResult 3 4 v,hExec,rfl,?_,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · simp only [copyAssignments,List.length_cons,List.length_nil]
    omega
  · apply cached_transfer rows count source output row s _ hc
    intro i hi
    exact (out.indices i (by omega)).trans (hHigh i hi)
  · intro i hi
    have h:=out.coefficients i hi
    rw [NLANewtonReciprocal.truncate_coeff_below count _ i hi] at h
    exact h
  · intro z hz
    exact (out.memory z hz).trans (congrFun hMemory z)

end NLAFFTClientBatchedRowReverseCopy
