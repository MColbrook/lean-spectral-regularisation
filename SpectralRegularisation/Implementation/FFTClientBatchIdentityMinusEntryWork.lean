module

/- Attributed higher-client port of BatchIdentityMinusEntryWork; original guarded source
SHA256 fd1847ae1aa9d6aae252d414097e8a90802744453c7310ce73b9ef7c1ccc0709. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusGatherWork
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusMemoryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusCalls NLAFFTClientBatchIdentityMinusData
open NLAFFTClientBatchIdentityMinusMetadata NLAFFTClientBatchIdentityMinusGeometry
open NLAFFTClientBatchIdentityMinusGather NLAFFTClientBatchIdentityMinusMemory NLAReferenceCauchyPencilEntry

structure EntryOutput (N k T A row col ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute batchProgram ticks initial=some final
  pc : final.pc=address 8
  clock : ticks≤47*N+55
  cache : ColumnReady N k T A row col final
  values : ∀j, j < N → readComplex final.memory T (matrixEntryIndex k row col j)=
    (if row=col then 1 else 0)-readComplex initial.memory T (matrixEntryIndex k row col j)
  other : ∀r, r < k → ∀c, c < k → r*k+c≠row*k+col → ∀j, j < N →
    readComplex final.memory T (matrixEntryIndex k r c j)=
      readComplex initial.memory T (matrixEntryIndex k r c j)
  memory : ∀x,(x < T ∨ T+2*N*k*k≤x) ∧ (x < A ∨ A+2*N≤x) →
    final.memory x=initial.memory x
  indices : ∀i,47900≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i

theorem entry_execute (N k T A row col : ℕ) (s : MachineState)
    (hp : s.pc=address 4) (hc : ColumnReady N k T A row col s)
    (hr : row < k) (hcol : col < k) (hA : T+2*(N+1)*k*k≤A) :
    ∃ticks final,EntryOutput N k T A row col ticks s final := by
  obtain ⟨tg,gathered,hg⟩:=gather_execute N k T A row col s hp hc hr hcol hA
  let args:=prepared 6 7 writerAssignments gathered
  have hargs:=writer_arguments N k T A row col gathered hg.cache
  have hSetup : execute batchProgram 7 gathered=some args :=
    setup_execution 6 7 writerAssignments (by decide) rfl gathered hg.pc
  let start : MachineState:={args with pc:=0}
  have hTableA : T+2*N*k*k≤A:=table_before_scratch N k T A hA
  obtain ⟨tw,result,he,hh,hclock,hpost⟩:=entryStandalone N k row col A T start rfl
    hargs.2.1 hargs.2.2.1 hargs.2.2.2.1 hargs.2.2.2.2.1
    hargs.2.2.2.2.2.1 hargs.2.2.2.2.2.2 (Or.inr ⟨hr,hcol⟩) (Or.inr hTableA)
  let final:=callResult 7 8 result
  have hCall : execute batchProgram (tw+1) args=some final :=
    execute_call 7 8 entryProgram (by decide) rfl args result
      (prepared_pc 6 7 writerAssignments gathered) tw he hh
  have hMem : start.memory=gathered.memory:=prepared_memory 6 7 writerAssignments gathered
  refine ⟨tg+tw+8,final,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show tg+tw+8=tg+(7+(tw+1)) by omega,
      execute_add,hg.execution,Option.bind_some,
      execute_add,hSetup,Option.bind_some]
    exact hCall
  · have hgclock:=hg.clock
    omega
  · apply column_high_transfer N k T A row col args final hargs.1
    intro i hri
    exact hpost.2.2.2.2.1 i (by omega)
  · intro j hj
    change readComplex result.memory T (matrixEntryIndex k row col j)=_
    have h:=hpost.2.1 j hj
    have hv : readComplex start.memory A j=
        readComplex s.memory T (matrixEntryIndex k row col j) := by
      rw [hMem]
      exact hg.values j hj
    rw [hv] at h
    exact h
  · intro r hkr c hkc hne j hj
    change readComplex result.memory T (matrixEntryIndex k r c j)=_
    have hw:=writer_other_entry N k row col r c j T A start result hpost
      hr hcol hkr hkc hne
    rw [hMem] at hw
    exact hw.trans (copier_table_entry N k r c j T A s gathered hg.memory hkr hkc hj hTableA)
  · intro x hx
    have hw:=writer_outside_table N k row col T A start result hpost hr hcol x hx.1
    exact hw.trans ((congrFun hMem x).trans (hg.memory x hx.2))
  · intro i hri
    exact (hpost.2.2.2.2.1 i (by omega)).trans
      ((setting_high 6 7 writerAssignments gathered
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) i hri).trans (hg.indices i hri))
  · intro i hri
    exact (hpost.2.2.2.2.2 i (by omega)).trans
      ((congrFun (prepared_reals 6 7 writerAssignments gathered) i).trans (hg.reals i hri))

end NLAFFTClientBatchIdentityMinusEntry
