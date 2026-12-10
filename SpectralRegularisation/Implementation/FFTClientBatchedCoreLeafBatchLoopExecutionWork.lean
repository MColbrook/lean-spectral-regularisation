module

/- Attributed source port of BatchedCoreLeafBatchLoopExecutionWork; original pinned source SHA256 40af04cbb32f67b9b8787a2f0567cbc71e4d9f9741272c2c9b0d097ba748e629. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafBatchLoopInvariantWork

@[expose] public section

/-! Actual repetition of the semantic RHS batch. The mathematical covering
count bounds the proof; the executable code uses only the ordinary guard. -/
noncomputable section
namespace NLAFFTClientBatchedCoreLeafBatchLoopExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafBatchData NLAFFTClientBatchedCoreLeafBatchCache
open NLAFFTClientBatchedCoreLeafBatchAlgebra NLAFFTClientBatchedCoreLeafBatchLoopData NLAFFTClientBatchedCoreLeafBatchLoopInvariant
open NLAFFTClientBatchedCoreLeafBatchLoopProgram NLAFFTClientBatchedCoreLeafBatchLoopCode
variable {q R : ℕ}

theorem guard_fetch (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (leafLoopProgram K scheme)[address K scheme 1]?=
      some (.indexBranchLT 24100 24002 (address K scheme 2) (address K scheme 3)) := by
  rw [program_split K scheme 1 (by decide),←beforeBlocks_length K scheme 1 (by decide)]
  simp [block]

theorem loop_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : NLAFFTClientBatchedCoreLeafBatchData.RootValid L) (initial : MachineState)
    (remaining done : ℕ) (s : MachineState) (hpc : s.pc=address K scheme 1)
    (hCount : done+remaining=batches L) (h : Invariant K q R L initial done s) :
    ∃ ticks t, execute (leafLoopProgram K scheme) ticks s=some t ∧ Halted (leafLoopProgram K scheme) t ∧
      t.pc=address K scheme 3 ∧ ticks ≤ remaining*roundBudget K q R L+1 ∧
      Invariant K q R L initial (batches L) t := by
  induction remaining generalizing done s with
  | zero =>
    have hd : done=batches L := by omega
    have hStart : s.indices 24100=L.beta := by rw [h.start_eq,hd,batchStart_end L v.order_pos]
    let t : MachineState:={s with pc:=address K scheme 3}
    have he : execute (leafLoopProgram K scheme) 1 s=some t := by
      simp [execute,step,hpc,guard_fetch,hStart,h.cached.beta_eq,t]
    refine ⟨1,t,he,program_halted K scheme t rfl,rfl,by omega,?_⟩
    rw [←hd]
    exact invariant_transfer K q R L initial s t done h rfl rfl rfl
  | succ remaining ih =>
    have hd : done<batches L := by omega
    have hBelow:=(batchStart_before L done v.order_pos hd).2
    let u : MachineState:={s with pc:=address K scheme 2}
    have he1 : execute (leafLoopProgram K scheme) 1 s=some u := by
      simp [execute,step,hpc,guard_fetch,h.start_eq,h.cached.beta_eq,hBelow,u]
    have h0 : Invariant K q R L initial done {u with pc:=0} :=
      invariant_transfer K q R L initial s _ done h rfl rfl rfl
    obtain ⟨tb,b,eb,hb,pb,cb,sb,tbBound,ub,mb,fb,ib,rb⟩:=
      NLAFFTClientBatchedCoreLeafBatchExecution.leafBatchProgram_correct K scheme hK hq L (batchStart L done)
        v (Nat.le_of_lt hBelow) {u with pc:=0} rfl h0.cached h0.start_eq
    have hCall:=NLAFFTClientBatchedCoreLeafBatchLoopCode.execute_call K scheme 2 1
      (NLAFFTClientBatchedCoreLeafBatchProgram.leafBatchProgram K scheme) (by decide) rfl u b rfl tb eb hb
    let next:=NLAFFTClientBatchedCoreLeafBatchLoopCode.callResult K scheme 2 1 b
    have hNextB : Invariant K q R L initial (done+1) b :=
      invariant_step K q R L initial {u with pc:=0} b done v hd h0 cb sb ub mb fb ib rb
    have hNext : Invariant K q R L initial (done+1) next :=
      invariant_transfer K q R L initial b next (done+1) hNextB rfl rfl rfl
    obtain ⟨tl,t,el,hh,pt,tc,ht⟩:=ih (done+1) next rfl (by omega) hNext
    have he : execute (leafLoopProgram K scheme) (1+((tb+1)+tl)) s=some t := by
      rw [execute_add,he1,Option.bind_some,execute_add,hCall,Option.bind_some]
      exact el
    refine ⟨_,t,he,hh,pt,?_,ht⟩
    have hBudget:=batchClock_le K q R L (batchStart L done)
    nlinarith only [tc,tbBound,hBudget]

theorem initialize_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ t,execute (leafLoopProgram K scheme) 20 s=some t ∧ t.pc=address K scheme 1 ∧
      Invariant K q R L s 0 t := by
  let args:=NLAFFTClientBatchedCoreLeafBatchProgram.initializeAssignments
  let initial : MachineState:={s with pc:=0}
  let u:=run args initial
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  have hv:=NLAFFTClientBatchedCoreLeafBatchCache.initialize_values L initial hi0
  obtain ⟨he,hh,_⟩:=program_correct args initial rfl
  have hpc' : s.pc=address K scheme 0 := by simpa [address] using hpc
  have hCall:=NLAFFTClientBatchedCoreLeafBatchLoopCode.execute_call K scheme 0 1
    (program args) (by decide) rfl s u hpc' _ he hh
  let t:=NLAFFTClientBatchedCoreLeafBatchLoopCode.callResult K scheme 0 1 u
  have hm : t.memory=s.memory :=run_memory args initial
  have hr : t.registers=s.registers :=run_reals args initial
  have hHigh : ∀ i, 24200 ≤ i → t.indices i=s.indices i := by
    intro i his
    change (run args initial).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hw : ∀ a∈args,destination a<24200 := by
      simp [args,NLAFFTClientBatchedCoreLeafBatchProgram.initializeAssignments,
        NLAFFTClientBatchedCoreLeafBatchProgram.rootAssignments,destination]
    have hd:=hw a ha
    omega
  have hLength : args.length=19 :=rfl
  refine ⟨t,by simpa only [hLength] using hCall,rfl,?_⟩
  refine ⟨cached_transfer L u t hv.1 (fun _ _ _ => rfl),?_,?_,?_,?_,hHigh,?_⟩
  · change (run args initial).indices 24100=batchStart L 0
    rw [batchStart_zero]
    exact hv.2
  · intro z _
    exact congrFun hm z
  · intro col k hk
    simp [hm,batchStart_zero]
  · intro z _ _ _
    exact congrFun hm z
  · intro i _
    exact congrFun hr i

def Updated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ col : Fin L.beta,∀ k<L.outputCount,outputValue L memory col.val k=
    outputValue L initial col.val k+(NLAFFTClientBatchedCoreLeafSourceAlgebra.sourceLeaf L initial col).coeff k

theorem leafLoopProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (v : NLAFFTClientBatchedCoreLeafBatchData.RootValid L)
    (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ ticks t,execute (leafLoopProgram K scheme) ticks s=some t ∧ Halted (leafLoopProgram K scheme) t ∧
      t.pc=address K scheme 3 ∧ Cached L t ∧ t.indices 24100=L.beta ∧
      ticks≤batches L*roundBudget K q R L+21 ∧ Updated L s.memory t.memory ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧ MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,24200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,pa,ha⟩:=initialize_execute K scheme L s hpc hi
  obtain ⟨tl,t,el,hh,pt,tc,ht⟩:=loop_execute K scheme hK hq L v s (batches L) 0 a pa (by omega) ha
  refine ⟨20+tl,t,?_,hh,pt,ht.cached,?_,by omega,?_,ht.memoryPrefix,ht.memoryFrame,ht.indexFrame,ht.realFrame⟩
  · rw [execute_add,ea,Option.bind_some]
    exact el
  · rw [ht.start_eq,batchStart_end L v.order_pos]
  · intro col k hk
    simpa only [batchStart_end L v.order_pos,if_pos col.isLt] using ht.output col k hk

end NLAFFTClientBatchedCoreLeafBatchLoopExecution

