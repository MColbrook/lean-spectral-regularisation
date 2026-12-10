module

/- Attributed source port of BatchedCoreRhsBatchLoopExecutionWork; original pinned source SHA256 2a425f54e3a5469c5f6d3ed7db8d24aac82994d0aaa1cff54641c6f5e83ac54f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchLoopInvariantWork

@[expose] public section

/-! Actual repetition of the semantic RHS batch. The mathematical covering
count bounds the proof; the executable code uses only the ordinary guard. -/
noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchLoopExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreRhsBatchData NLAFFTClientBatchedCoreRhsBatchCache
open NLAFFTClientBatchedCoreRhsBatchAlgebra NLAFFTClientBatchedCoreRhsBatchLoopData NLAFFTClientBatchedCoreRhsBatchLoopInvariant
open NLAFFTClientBatchedCoreRhsBatchLoopProgram NLAFFTClientBatchedCoreRhsBatchLoopCode
variable {q R : ℕ}

theorem guard_fetch (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (rhsLoopProgram K scheme)[address K scheme 1]?=
      some (.indexBranchLT 22000 18002 (address K scheme 2) (address K scheme 3)) := by
  rw [program_split K scheme 1 (by decide),←beforeBlocks_length K scheme 1 (by decide)]
  simp [block]

theorem loop_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : NLAFFTClientBatchedCoreRhsBatchLoopData.Valid L) (initial : MachineState)
    (remaining done : ℕ) (s : MachineState) (hpc : s.pc=address K scheme 1)
    (hCount : done+remaining=batches L) (h : Invariant K q R L initial done s) :
    ∃ ticks t, execute (rhsLoopProgram K scheme) ticks s=some t ∧ Halted (rhsLoopProgram K scheme) t ∧
      t.pc=address K scheme 3 ∧ ticks ≤ remaining*roundBudget K q R L+1 ∧
      Invariant K q R L initial (batches L) t := by
  induction remaining generalizing done s with
  | zero =>
    have hd : done=batches L := by omega
    have hStart : s.indices 22000=L.beta := by rw [h.start_eq,hd,batchStart_end L v.channels_pos]
    let t : MachineState:={s with pc:=address K scheme 3}
    have he : execute (rhsLoopProgram K scheme) 1 s=some t := by
      simp [execute,step,hpc,guard_fetch,hStart,h.cached.1.beta_eq,t]
    refine ⟨1,t,he,program_halted K scheme t rfl,rfl,by omega,?_⟩
    rw [←hd]
    exact invariant_transfer K q R L initial s t done h rfl rfl rfl
  | succ remaining ih =>
    have hd : done<batches L := by omega
    have hBelow:=(batchStart_before L done v.channels_pos hd).2
    let u : MachineState:={s with pc:=address K scheme 2}
    have he1 : execute (rhsLoopProgram K scheme) 1 s=some u := by
      simp [execute,step,hpc,guard_fetch,h.start_eq,h.cached.1.beta_eq,hBelow,u]
    have h0 : Invariant K q R L initial done {u with pc:=0} :=
      invariant_transfer K q R L initial s _ done h rfl rfl rfl
    obtain ⟨tb,b,eb,hb,pb,cb,sb,tbBound,ub,mb,fb,ib,rb⟩:=
      NLAFFTClientBatchedCoreRhsBatchExecution.rhsBatchProgram_correct K scheme hK hq L (batchStart L done)
        {u with pc:=0} rfl h0.cached h0.start_eq (valid_at L v _ hBelow)
    have hCall:=NLAFFTClientBatchedCoreRhsBatchLoopCode.execute_call K scheme 2 1
      (NLAFFTClientBatchedCoreRhsBatchProgram.rhsBatchProgram K scheme) (by decide) rfl u b rfl tb eb hb
    let next:=NLAFFTClientBatchedCoreRhsBatchLoopCode.callResult K scheme 2 1 b
    have hNextB : Invariant K q R L initial (done+1) b :=
      invariant_step K q R L initial {u with pc:=0} b done v hd h0 cb sb ub mb fb ib rb
    have hNext : Invariant K q R L initial (done+1) next :=
      invariant_transfer K q R L initial b next (done+1) hNextB rfl rfl rfl
    obtain ⟨tl,t,el,hh,pt,tc,ht⟩:=ih (done+1) next rfl (by omega) hNext
    have he : execute (rhsLoopProgram K scheme) (1+((tb+1)+tl)) s=some t := by
      rw [execute_add,he1,Option.bind_some,execute_add,hCall,Option.bind_some]
      exact el
    refine ⟨_,t,he,hh,pt,?_,ht⟩
    have hBudget:=batchClock_le K q R L (batchStart L done)
    nlinarith only [tc,tbBound,hBudget]

theorem initialize_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=0) (hc : Cached L s) :
    ∃ t, execute (rhsLoopProgram K scheme) 2 s=some t ∧ t.pc=address K scheme 1 ∧
      Invariant K q R L s 0 t := by
  let initial : MachineState:={s with pc:=0}
  let u:=run initializeAssignments initial
  obtain ⟨he,hh,_⟩:=program_correct initializeAssignments initial rfl
  have hpc' : s.pc=address K scheme 0 := by simpa [address] using hpc
  have hCall:=NLAFFTClientBatchedCoreRhsBatchLoopCode.execute_call K scheme 0 1
    (program initializeAssignments) (by decide) rfl s u hpc' _ he hh
  let t:=NLAFFTClientBatchedCoreRhsBatchLoopCode.callResult K scheme 0 1 u
  have hm : t.memory=s.memory := run_memory initializeAssignments initial
  have hr : t.registers=s.registers := run_reals initializeAssignments initial
  have hi : ∀ i,22100 ≤ i → t.indices i=s.indices i := by
    intro i his
    change (run initializeAssignments initial).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have hw : ∀ a∈initializeAssignments,destination a=22000 := by simp [initializeAssignments,destination]
    have hd:=hw a ha
    omega
  refine ⟨t,by simpa [initializeAssignments] using hCall,rfl,?_⟩
  · exact ⟨cached_transfer L u t (cached_run L initializeAssignments initial
      (cached_transfer L s _ hc (fun _ _ _ => rfl)) (by simp [initializeAssignments,destination]))
        (fun _ _ _ => rfl),
      by simp [t,u,initial,NLAFFTClientBatchedCoreRhsBatchLoopCode.callResult,relocateState,
        initializeAssignments,run,applyAssignment,destination,value,batchStart],
      by simpa only [hm] using (show ∀ z,z<tileBase L → s.memory z=s.memory z by intros;rfl),
      by intros;simp [hm,outputValue,batchStart],
      (fun z _ _ _ => congrFun hm z),hi,
      by intro i _;exact congrFun hr i⟩

def Updated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ col<L.beta,∀ k<L.outputCount,outputValue L memory col k=
    outputValue L initial col k+(batchContribution L 0 L.beta initial col).coeff k

theorem rhsLoopProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : NLAFFTClientBatchedCoreRhsBatchLoopData.Valid L) (s : MachineState)
    (hpc : s.pc=0) (hc : Cached L s) :
    ∃ ticks t, execute (rhsLoopProgram K scheme) ticks s=some t ∧ Halted (rhsLoopProgram K scheme) t ∧
      t.pc=address K scheme 3 ∧ Cached L t ∧ t.indices 22000=L.beta ∧
      ticks ≤ batches L*roundBudget K q R L+3 ∧ Updated L s.memory t.memory ∧
      (∀ z,z<tileBase L → t.memory z=s.memory z) ∧ MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,22100 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,pa,ha⟩:=initialize_execute K scheme L s hpc hc
  obtain ⟨tl,t,el,hh,pt,tc,ht⟩:=loop_execute K scheme hK hq L v s (batches L) 0 a pa (by omega) ha
  refine ⟨2+tl,t,?_,hh,pt,ht.cached,?_,by omega,?_,ht.memoryPrefix,ht.memoryFrame,ht.indexFrame,ht.realFrame⟩
  · rw [execute_add,ea,Option.bind_some]
    exact el
  · rw [ht.start_eq,batchStart_end L v.channels_pos]
  · intro col hcol k hk
    simpa only [batchStart_end L v.channels_pos,if_pos hcol] using ht.output col hcol k hk

end NLAFFTClientBatchedCoreRhsBatchLoopExecution
