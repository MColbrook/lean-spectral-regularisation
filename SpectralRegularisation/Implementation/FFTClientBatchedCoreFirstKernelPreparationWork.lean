module

/- Attributed source port of BatchedCoreFirstKernelPreparationWork; original pinned source SHA256 3b124640c5532ef1af0662ce659ff8eaf02777a39477c6f092199503a33dda1d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductCacheWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelCodeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreFirstKernelPreparation
open NLAFFTClientBatchedCoreFirstKernelCode
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductCache NLAFFTClientBatchedCoreFirstKernelCode
variable {q R : ℕ}

theorem setup_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t, execute (firstKernelProgram K scheme) 28 s=some t ∧ t.pc=address K scheme 1 ∧
      Base L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  let u:=run setupAssignments initial
  obtain ⟨he,hh,_⟩:=program_correct setupAssignments initial rfl
  have hStart : s.pc=address K scheme 0 := by simpa [address] using hpc
  have hExec:=execute_call K scheme 0 1 (program setupAssignments) (by decide) rfl s u hStart _ he hh
  have hiInitial : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  refine ⟨callResult K scheme 0 1 u,by simpa [setupAssignments] using hExec,rfl,
    base_transfer L u _ (setup_base L initial hiInitial) (fun _ _ => rfl),
    run_memory setupAssignments initial,run_reals setupAssignments initial,?_⟩
  intro i hi
  change (run setupAssignments initial).indices i=s.indices i
  apply run_index_outside
  intro a ha
  have hWrites : ∀ a∈setupAssignments, destination a<18200 := by simp [setupAssignments,destination]
  have hDest:=hWrites a ha
  omega

theorem assignments_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (args : List Assignment) (b next : ℕ) (hb : b<15)
    (hBlock : block K scheme b=call K scheme b next (program args))
    (hKeeps : ∀ a∈args, ¬baseSlot (destination a))
    (hWrites : ∀ a∈args, destination a<18200)
    (s : MachineState) (hpc : s.pc=address K scheme b) (hc : Base L s) :
    ∃ t, execute (firstKernelProgram K scheme) (args.length+1) s=some t ∧
      t.pc=address K scheme next ∧ Base L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) := by
  let u:=run args {s with pc:=0}
  obtain ⟨he,hh,_⟩:=program_correct args {s with pc:=0} rfl
  refine ⟨callResult K scheme b next u,execute_call K scheme b next _ hb hBlock s u hpc _ he hh,rfl,
    ?_,run_memory args _,run_reals args _,rfl,?_⟩
  · apply base_transfer L s _ hc
    intro i hi
    change (run args {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    intro a ha heq
    apply hKeeps a ha
    simpa only [←heq] using hi
  · intro i hi
    change (run args {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hDest:=hWrites a ha
    omega

theorem cover_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=address K scheme 1) (hc : Base L s)
    (hPrecision : 0<L.halfPrecision) :
    ∃ t, execute (firstKernelProgram K scheme) (3*chunks L+8) s=some t ∧
      t.pc=address K scheme 3 ∧ Base L t ∧ t.indices 1611=chunks L ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 18000 ≤ i → t.indices i=s.indices i) := by
  have hKeeps : ∀ a∈coverAssignments, ¬baseSlot (destination a) := by
    simp [coverAssignments,destination,baseSlot]
  have hWrites : ∀ a∈coverAssignments, destination a<18200 := by simp [coverAssignments,destination]
  obtain ⟨ready,hE,hP,hC,hM,hR,hI,hH⟩:=assignments_execute K scheme L coverAssignments 1 2
    (by decide) rfl hKeeps hWrites s hpc hc
  have hArgs : ready.indices 1600=L.weightCount ∧ ready.indices 1601=L.halfPrecision := by
    simp [hI,coverAssignments,run,applyAssignment,destination,value,hc.weightCount_eq,hc.precision_eq,hc.zero_eq]
  have hReadyHigh : ∀ i, 18000 ≤ i → ready.indices i=s.indices i := by
    intro i hi
    rw [hI]
    apply run_index_outside
    intro a ha
    have hLow : ∀ a∈coverAssignments, destination a<18000 := by simp [coverAssignments,destination]
    have hDest:=hLow a ha
    omega
  obtain ⟨u,he,hh,_,_,hCount,_,_,_,hm,hr,hidx⟩:=NLANaturalTileCover.coverProgram_correct
    L.weightCount L.halfPrecision hPrecision {ready with pc:=0} rfl hArgs.1 hArgs.2
  have hCall:=execute_call K scheme 2 3 NLANaturalTileCover.coverProgram (by decide) rfl
    ready u hP (3*chunks L+4) he hh
  have hE3 : execute (firstKernelProgram K scheme) 3 s=some ready := by simpa [coverAssignments] using hE
  have hExec : execute (firstKernelProgram K scheme) (3*chunks L+8) s=some (callResult K scheme 2 3 u) := by
    rw [show 3*chunks L+8=3+(3*chunks L+4+1) by omega,execute_add,hE3,Option.bind_some]
    exact hCall
  refine ⟨callResult K scheme 2 3 u,hExec,rfl,?_,hCount,hm.trans hM,hr.trans hR,?_⟩
  · apply base_transfer L ready _ hC
    intro i hi
    exact hidx i (by dsimp only [baseSlot] at hi;omega)
      (by dsimp only [baseSlot] at hi;omega) (by dsimp only [baseSlot] at hi;omega)
  · intro i hi
    exact (hidx i (by omega) (by omega) (by omega)).trans (hReadyHigh i hi)

end NLAFFTClientBatchedCoreFirstKernelPreparation

