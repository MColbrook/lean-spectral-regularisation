module

/- Attributed higher-client port of BatchIdentityMinusGatherWork; original guarded source
SHA256 c53679fd7e7572216f6cb597bd8949bd3ffb41af18624935a2cf17c6c228897a. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusMetadataWork
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusGather
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusCalls
open NLAFFTClientBatchIdentityMinusData NLAFFTClientBatchIdentityMinusMetadata NLAFFTClientBatchIdentityMinusGeometry
open NLAReferenceCauchyPencilEntry

structure Gathered (N k T A row col ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute batchProgram ticks initial=some final
  pc : final.pc=address 6
  clock : ticks≤28*N+37
  cache : ColumnReady N k T A row col final
  values : ∀j, j < N → readComplex final.memory A j=
    readComplex initial.memory T (matrixEntryIndex k row col j)
  memory : ∀x, x < A ∨ A+2*N≤x → final.memory x=initial.memory x
  indices : ∀i,47900≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i

theorem gather_execute (N k T A row col : ℕ) (s : MachineState)
    (hp : s.pc=address 4) (hc : ColumnReady N k T A row col s)
    (hr : row < k) (hcol : col < k) (hA : T+2*(N+1)*k*k≤A) :
    ∃ticks final,Gathered N k T A row col ticks s final := by
  let args:=prepared 4 5 gatherAssignments s
  have hargs:=gather_arguments N k T A row col s hc
  have hSetup : execute batchProgram 11 s=some args :=
    setup_execution 4 5 gatherAssignments (by decide) rfl s hp
  let start : MachineState:={args with pc:=0}
  obtain ⟨tc,result,he,hh,hpc,hclock,hCopied,h0,h1,h15,h16,hm,hi,hre⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct N 1 (k*k) 1 (T+2*(row*k+col)) A
      start rfl hargs.2.1 hargs.2.2.1 hargs.2.2.2.1 hargs.2.2.2.2.1
      hargs.2.2.2.2.2.1 hargs.2.2.2.2.2.2 (stride_positive k row hr) (by decide)
      (Or.inl (gather_separate N k row col T A hr hcol hA))
  let final:=callResult 5 6 result
  have hCall : execute batchProgram (tc+1) args=some final :=
    execute_call 5 6 NLAStridedRowCopyProgram.rowCopyProgram (by decide) rfl args result
      (prepared_pc 4 5 gatherAssignments s) tc he hh
  have hMem : start.memory=s.memory:=prepared_memory 4 5 gatherAssignments s
  refine ⟨tc+12,final,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [show tc+12=11+(tc+1) by omega,execute_add,hSetup,Option.bind_some]
    exact hCall
  · nlinarith
  · apply column_high_transfer N k T A row col args final hargs.1
    intro i hri
    exact hi i (by omega)
  · intro j hj
    change readComplex result.memory A j=_
    have hRead : readComplex result.memory A j=
        readComplex start.memory (T+2*(row*k+col)) (j*(k*k)) := by
      have hRe:=hCopied j hj 0 (by decide)
      have hIm:=hCopied j hj 1 (by decide)
      apply Complex.ext
      · simpa [readComplex,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hRe
      · simpa [readComplex,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hIm
    rw [hRead,gathered_word,hMem]
  · intro x hx
    exact (hm x (by simpa only [Nat.mul_one,Nat.mul_comm] using hx)).trans (congrFun hMem x)
  · intro i hri
    exact (hi i (by omega)).trans
      (setting_high 4 5 gatherAssignments s (Or.inr (Or.inr (Or.inl rfl))) i hri)
  · intro i hri
    exact (hre i hri).trans (congrFun (prepared_reals 4 5 gatherAssignments s) i)

end NLAFFTClientBatchIdentityMinusGather
