module

/- Attributed source port of BatchedCoreFirstKernelWindowCallWork; original pinned source SHA256 7e07bef135c145cec5342c3565a47f698d3e76f91073f075c7cee7918fc6cbb3. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductArgumentsWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelSelectionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreFirstKernelWindowCall
open NLAFFTClientBatchedCoreFirstKernelCode
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductCache NLAFFTClientBatchedCoreTwoProductBuffers
open NLAFFTClientBatchedCoreFirstKernelCode NLAFFTClientBatchedCoreTwoProductArguments
variable {q R : ℕ}

def windowClock (V : NLABatchedPolynomialWindowData.Layout) : ℕ :=
  V.outRows*V.outCols*(8*V.outCount+12*V.sourceCount+41)+42

theorem window_inputs_transfer (V : NLABatchedPolynomialWindowData.Layout) (s t : MachineState)
    (h : NLABatchedPolynomialWindowData.Inputs V s) (hi : t.indices=s.indices) :
    NLABatchedPolynomialWindowData.Inputs V t := by
  constructor
  · exact (congrFun hi 0).trans h.outRows
  · exact (congrFun hi 1).trans h.sourceRows
  · exact (congrFun hi 2).trans h.sourceCols
  · exact (congrFun hi 3).trans h.sourceCount
  · exact (congrFun hi 4).trans h.outCount
  · exact (congrFun hi 5).trans h.rowStart
  · exact (congrFun hi 6).trans h.colStart
  · exact (congrFun hi 7).trans h.rowStride
  · exact (congrFun hi 8).trans h.colStride
  · exact (congrFun hi 9).trans h.rowCap
  · exact (congrFun hi 10).trans h.outCols
  · exact (congrFun hi 11).trans h.shift
  · exact (congrFun hi 15).trans h.source
  · exact (congrFun hi 16).trans h.output

theorem arguments_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (args : List Assignment) (b next : ℕ) (hb : b<15)
    (hBlock : block K scheme b=call K scheme b next (program args))
    (hLow : ∀ a∈args, destination a<18000)
    (s : MachineState) (hpc : s.pc=address K scheme b) (h : Ready L s) :
    ∃ t, execute (firstKernelProgram K scheme) (args.length+1) s=some t ∧
      t.pc=address K scheme next ∧ Ready L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices=(run args {s with pc:=0}).indices ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) := by
  have hKeeps : ∀ a∈args, ¬baseSlot (destination a) := by
    intro a ha hs
    have hw:=hLow a ha
    dsimp only [baseSlot] at hs
    omega
  have hWrites : ∀ a∈args, destination a<18200 := by
    intro a ha
    have hw:=hLow a ha
    omega
  obtain ⟨t,he,hp,hc,hm,hr,hi,hh⟩:=NLAFFTClientBatchedCoreFirstKernelPreparation.assignments_execute
    K scheme L args b next hb hBlock hKeeps hWrites s hpc h.1
  have h0 : Ready L {s with pc:=0} := ready_transfer L s _ h (fun _ _ => rfl)
  have hu:=ready_run L args {s with pc:=0} h0 hLow
  exact ⟨t,he,hp,ready_transfer L _ t hu (fun _ _ => congrFun hi _),hm,hr,hi,hh⟩

theorem window_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (V : NLABatchedPolynomialWindowData.Layout)
    (args : List Assignment) (b kernel next : ℕ) (hb : b<15) (hk : kernel<15)
    (hArgsBlock : block K scheme b=call K scheme b kernel (program args))
    (hKernelBlock : block K scheme kernel=call K scheme kernel next NLABatchedPolynomialWindowProgram.panelProgram)
    (hLow : ∀ a∈args, destination a<18000)
    (hInput : ∀ u, Ready L u → NLABatchedPolynomialWindowData.Inputs V (run args u))
    (hBefore : V.source+2*(V.sourceRows*V.rowStride+V.sourceCols*V.colStride+V.sourceCount) ≤ V.output)
    (hShift : V.shift+V.sourceCount ≤ V.outCount)
    (s : MachineState) (hpc : s.pc=address K scheme b) (h : Ready L s) :
    ∃ ticks t, execute (firstKernelProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme next ∧ Ready L t ∧ ticks ≤ args.length+windowClock V+2 ∧
      NLABatchedPolynomialWindowData.Completed V t.memory s.memory (V.outRows*V.outCols) ∧
      (∀ z, z<V.output ∨ V.output+2*V.outCount*(V.outRows*V.outCols) ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,ha,hpa,hra,hma,hrra,hia,hha⟩:=arguments_execute K scheme L args b kernel hb hArgsBlock hLow s hpc h
  have h0 : Ready L {s with pc:=0} := ready_transfer L s _ h (fun _ _ => rfl)
  have haInput:=window_inputs_transfer V _ ready (hInput _ h0) hia
  have haInput0:=window_inputs_transfer V ready {ready with pc:=0} haInput rfl
  obtain ⟨tk,u,he,hh,_,ht,hw,_,_,_,_,_,hm,hi,hr⟩:=
    NLABatchedPolynomialWindowExecution.panelProgram_correct V {ready with pc:=0} rfl haInput0 hBefore hShift
  have hCall:=execute_call K scheme kernel next NLABatchedPolynomialWindowProgram.panelProgram
    hk hKernelBlock ready u hpa tk he hh
  have hExec : execute (firstKernelProgram K scheme) (args.length+1+(tk+1)) s=
      some (callResult K scheme kernel next u) := by
    rw [execute_add,ha,Option.bind_some]
    exact hCall
  refine ⟨args.length+1+(tk+1),callResult K scheme kernel next u,hExec,rfl,?_,?_,?_,?_,?_,?_⟩
  · apply ready_transfer L ready _ hra
    intro i hi'
    exact hi i (by omega)
  · dsimp only [windowClock]
    omega
  · change NLABatchedPolynomialWindowData.Completed V u.memory s.memory _
    rw [←hma]
    exact hw
  · intro z hz
    exact (hm z hz).trans (congrFun hma z)
  · intro i hi'
    exact (hi i (by omega)).trans (hha i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun hrra i)

end NLAFFTClientBatchedCoreFirstKernelWindowCall
