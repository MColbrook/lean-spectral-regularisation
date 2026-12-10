module

/- Attributed source port of BatchedCoreTwoProductJoinCallWork; original pinned source SHA256 e45667e5837643e6908cb5b3f48ed09ba2704dd98c37967cdf570372dff99e69. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductWindowCallWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreTwoProductJoinCall
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreTwoProductCode
open NLAFFTClientBatchedCoreTwoProductArguments NLAFFTClientBatchedCoreTwoProductWindowCall
variable {q R : ℕ}

theorem join_inputs_transfer (V : NLABatchedPolynomialJoinData.Layout) (s t : MachineState)
    (h : NLABatchedPolynomialJoinData.Inputs V s) (hi : t.indices=s.indices) :
    NLABatchedPolynomialJoinData.Inputs V t := by
  constructor
  · exact (congrFun hi 0).trans h.rows_eq
  · exact (congrFun hi 1).trans h.cols_eq
  · exact (congrFun hi 2).trans h.inputCount_eq
  · exact (congrFun hi 3).trans h.outputCount_eq
  · exact (congrFun hi 4).trans h.step_eq
  · exact (congrFun hi 5).trans h.shift_eq
  · exact (congrFun hi 15).trans h.source_eq
  · exact (congrFun hi 16).trans h.output_eq

theorem join_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=address K scheme 17) (h : Ready L s)
    (hBefore : bufferEnd L ≤ L.output) :
    ∃ ticks t, execute (twoProductProgram K scheme) ticks s=some t ∧ t.pc=address K scheme 19 ∧
      Ready L t ∧ ticks ≤ NLABatchedPolynomialJoinExecution.joinClock (joinLayout L)+10 ∧
      NLAFFTClientBatchedPolynomialJoinCorrectness.Updated (joinLayout L) s.memory t.memory ∧
      (∀ z, z<L.output ∨ NLABatchedPolynomialJoinData.outputEnd (joinLayout L) ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hLow : ∀ a∈joinAssignments, destination a<18000 := by simp [joinAssignments,destination]
  obtain ⟨ready,ha,hpa,hra,hma,hrra,hia,hha⟩:=arguments_execute K scheme L joinAssignments 17 18
    (by decide) rfl hLow s hpc h
  have h0 : Ready L {s with pc:=0} := ready_transfer L s _ h (fun _ _ => rfl)
  have haInput:=join_inputs_transfer (joinLayout L) _ ready (join_ready L _ h0) hia
  have haInput0:=join_inputs_transfer (joinLayout L) ready {ready with pc:=0} haInput rfl
  obtain ⟨tk,u,he,hh,_,ht,hu,_,_,_,_,hm,hi,hr⟩:=
    NLAFFTClientBatchedPolynomialJoinCorrectness.joinProgram_correct (joinLayout L) {ready with pc:=0}
      rfl haInput0 (source_before_join L hBefore)
  have hCall:=execute_call K scheme 18 19 NLABatchedPolynomialJoinProgram.joinProgram
    (by decide) rfl ready u hpa tk he hh
  have hExec : execute (twoProductProgram K scheme) (9+(tk+1)) s=
      some (callResult K scheme 18 19 u) := by
    rw [execute_add,show 9=joinAssignments.length+1 by rfl,ha,Option.bind_some]
    exact hCall
  refine ⟨9+(tk+1),callResult K scheme 18 19 u,hExec,rfl,?_,by omega,?_,?_,?_,?_⟩
  · apply ready_transfer L ready _ hra
    intro i hi'
    exact hi i (by omega)
  · simpa only [callResult,relocateState,hma] using hu
  · intro z hz
    exact (hm z hz).trans (congrFun hma z)
  · intro i hi'
    exact (hi i (by omega)).trans (hha i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun hrra i)

theorem return_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=address K scheme 19) (h : Ready L s) :
    ∃ t, execute (twoProductProgram K scheme) 2 s=some t ∧ Halted (twoProductProgram K scheme) t ∧
      t.pc=address K scheme 20 ∧ Ready L t ∧ t.indices 17=bufferEnd L ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) := by
  have hLow : ∀ a∈returnAssignments, destination a<18000 := by simp [returnAssignments,destination]
  obtain ⟨t,he,hp,hr,hm,hrr,hi,hh⟩:=arguments_execute K scheme L returnAssignments 19 20
    (by decide) rfl hLow s hpc h
  refine ⟨t,by simpa [returnAssignments] using he,program_halted K scheme t hp,hp,hr,?_,hm,hrr,hh⟩
  simp [hi,returnAssignments,run,applyAssignment,destination,value,h.1.zero_eq,h.2.1.end_eq]

end NLAFFTClientBatchedCoreTwoProductJoinCall
