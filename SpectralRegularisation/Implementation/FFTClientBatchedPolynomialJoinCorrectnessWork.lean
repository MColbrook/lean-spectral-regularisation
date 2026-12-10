module

/- Attributed source port of BatchedPolynomialJoinCorrectnessWork; original pinned source SHA256 374a5d5b51f88aa91710a2b94feee833122a61c39f9813a12cf2577ecf1ada43. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.BatchedPolynomialJoinExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedPolynomialJoinOuterSemanticWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedPolynomialJoinCorrectness
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialJoinProgram NLABatchedPolynomialJoinData
open NLABatchedPolynomialJoinControl NLABatchedPolynomialJoinReady NLABatchedPolynomialJoinExecution
open NLAFFTClientBatchedPolynomialJoinGeometry

def Updated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ col<L.cols, ∀ k<L.outputCount, outputValue L memory col k=
    outputValue L initial col k+(NLAFFTClientBatchedPolynomialJoinAlgebra.joinedPolynomial L initial col).coeff k

theorem joinProgram_correct (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s)
    (hBefore : L.source+inputWords L ≤ L.output) :
    ∃ ticks t, execute joinProgram ticks s=some t ∧ Halted joinProgram t ∧ t.pc=address 12 ∧
      ticks ≤ joinClock L ∧ Updated L s.memory t.memory ∧ t.indices 0=L.cols ∧ t.indices 1=L.outputCount ∧
      t.indices 15=L.output ∧ t.indices 16=outputEnd L ∧
      (∀ z, z<L.output ∨ outputEnd L≤z → t.memory z=s.memory z) ∧
      (∀ i, 16700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hES,hPS,hCS,hPointers,hSM,hSR,hSI⟩:=setup_execute L s hpc hi
  obtain ⟨a,hEA,hPA,hCA,hAlpha,hAM,hAI,hAR⟩:=alpha_execute L ready hPS hCS
  have hInv : NLAFFTClientBatchedPolynomialJoinOuterSemantic.Invariant L s 0 a := by
    have hContent : NLAFFTClientBatchedPolynomialJoinContent.OuterContent L s.memory a.memory 0 := by
      rw [hAM,hSM]
      exact NLAFFTClientBatchedPolynomialJoinContent.outer_zero L s.memory
    refine ⟨⟨hCA,?_,hAlpha,?_,?_,?_⟩,hContent⟩
    · exact ⟨(congrFun hAI 16600).trans hPointers.row_eq,
        (congrFun hAI 16602).trans hPointers.offset_eq,(congrFun hAI 16603).trans hPointers.source_eq⟩
    · intro z _
      exact (congrFun hAM z).trans (congrFun hSM z)
    · intro i hi
      exact (congrFun hAI i).trans (hSI i hi)
    · intro i hi
      exact (hAR i hi).trans (congrFun hSR i)
  obtain ⟨tl,u,hEL,hPU,hTL,hFinal⟩:=NLAFFTClientBatchedPolynomialJoinOuterSemantic.outer_loop_execute L s a hPA hInv hBefore
  have hKeeps : ∀ a∈returnAssignments, ¬paramSlot (destination a) := by
    simp [returnAssignments,destination,paramSlot]
  obtain ⟨t,hER,hPT,hCT,hRM,hRR,hRI⟩:=assignments_execute L returnAssignments 11 12
    (by decide) rfl hKeeps u hPU hFinal.params
  have hER5 : execute joinProgram 5 u=some t := by simpa [returnAssignments] using hER
  have he : execute joinProgram (23+3+tl+5) s=some t := by
    rw [execute_add,execute_add,execute_add,hES,Option.bind_some,hEA,Option.bind_some,hEL,Option.bind_some]
    exact hER5
  have hcInitial : Params L {u with pc:=0}:=params_transfer L u _ hFinal.params (fun _ _ => rfl)
  have hReturn : t.indices 0=L.cols ∧ t.indices 1=L.outputCount ∧
      t.indices 15=L.output ∧ t.indices 16=outputEnd L := by
    simpa only [hRI] using return_ready L {u with pc:=0} hcInitial
  have hUpdated : Updated L s.memory t.memory := by
    intro col hc k hk
    rw [hRM,NLAFFTClientBatchedPolynomialJoinAlgebra.joined_coefficient]
    exact hFinal.content col hc k hk
  refine ⟨23+3+tl+5,t,he,program_halted t hPT,hPT,?_,hUpdated,hReturn.1,hReturn.2.1,
    hReturn.2.2.1,hReturn.2.2.2,?_,(execute_frames _ s _ he).1,(execute_frames _ s _ he).2⟩
  · dsimp only [joinClock]
    omega
  · intro z hz
    exact (congrFun hRM z).trans (hFinal.memoryFrame z hz)

theorem joinProgram_correct_in_caller (before after : Program) (stop : Instruction)
    (L : Layout) (s : MachineState) (hpc : s.pc=before.length) (hi : Inputs L s)
    (hBefore : L.source+inputWords L ≤ L.output) :
    ∃ ticks t, execute (embedProgram before joinProgram after stop) ticks s=some t ∧
      (embedProgram before joinProgram after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address 12 ∧ ticks ≤ joinClock L ∧ Updated L s.memory t.memory ∧
      t.indices 0=L.cols ∧ t.indices 1=L.outputCount ∧ t.indices 15=L.output ∧ t.indices 16=outputEnd L ∧
      (∀ z, z<L.output ∨ outputEnd L≤z → t.memory z=s.memory z) ∧
      (∀ i, 16700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hiInitial : Inputs L initial := by
    rcases hi with ⟨h0,h1,h2,h3,h4,h5,h15,h16⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h15,h16⟩
  obtain ⟨ticks,t,he,hh,hpt,ht,hUpdated,h0,h1,h15,h16,hm,hIdx,hReal⟩:=
    joinProgram_correct L initial rfl hiInitial hBefore
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length t,?_,?_,?_,ht,hUpdated,h0,h1,h15,h16,hm,hIdx,hReal⟩
  · simpa only [hStart] using embedProgram_execute before joinProgram after stop ticks initial t he
  · exact embedProgram_halt_target before joinProgram after stop t hh
  · change before.length+t.pc=before.length+address 12
    rw [hpt]


end NLAFFTClientBatchedPolynomialJoinCorrectness
