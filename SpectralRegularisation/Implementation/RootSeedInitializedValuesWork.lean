module

public import SpectralRegularisation.Implementation.RootSeedInitializedSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem copyAH_values {initial s : MachineState} (h : Cache initial s) :
    (run copyAHAssignments s).indices 0=initial.indices 0*initial.indices 0 ∧
    (run copyAHAssignments s).indices 15=initial.indices 15 ∧
    (run copyAHAssignments s).indices 16=initial.indices 16 ∧
    (run copyAHAssignments s).indices 61010=s.indices 18 :=by
  simp [copyAHAssignments,run,applyAssignment,destination,value,
    h.count,h.abase,h.hbase,h.zero]

theorem identityU_values {initial s : MachineState} (h : Cache initial s) :
    (run identityUAssignments s).indices 0=initial.indices 0 ∧
    (run identityUAssignments s).indices 16=initial.indices 17 :=by
  simp [identityUAssignments,run,applyAssignment,destination,value,h.count,h.ubase,h.zero]

theorem copyUV_values {initial s : MachineState} (h : Cache initial s) :
    (run copyUVAssignments s).indices 0=initial.indices 0*initial.indices 0 ∧
    (run copyUVAssignments s).indices 15=initial.indices 17 ∧
    (run copyUVAssignments s).indices 16=initial.indices 18 :=by
  simp [copyUVAssignments,run,applyAssignment,destination,value,h.count,h.ubase,h.vbase,h.zero]

theorem setters_bits (args : List Assignment)
    (hArgs : args ∈ [identityUAssignments,copyUVAssignments,reductionAssignments,restoreAssignments])
    (s : MachineState) : (run args s).indices 61010=s.indices 61010 :=by
  apply run_index_outside
  have hd : ∀a ∈ args, destination a < 61010 :=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs
    rcases hArgs with rfl|rfl|rfl|rfl <;>
      simp [identityUAssignments,copyUVAssignments,reductionAssignments,
        restoreAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

theorem reduction_layout (initial s : MachineState) (hL : Layout initial) :
    NLARootSeedReductionMachine.Layout (reductionState initial s) :=by
  constructor
  · simpa [reductionState,Function.update_apply] using hL.count
  · simpa [reductionState,Function.update_apply] using hL.hu
  · simpa [reductionState,Function.update_apply] using hL.uv
  · simpa [reductionState,Function.update_apply] using hL.vk
  · simpa [reductionState,Function.update_apply] using hL.kw
  · simpa [reductionState,Function.update_apply] using hL.wx
  · simpa [reductionState,Function.update_apply] using hL.xy

theorem copy_matrix (n source target : ℕ) (s f : MachineState)
    (hw : ∀j < n*n, NLAPolynomialDegree.readComplex f.memory target j=
      NLAPolynomialDegree.readComplex s.memory source j) :
    NLARootSeedKrylovWordBridge.matrixWords n target f.memory=
      NLARootSeedKrylovWordBridge.matrixWords n source s.memory :=by
  ext row col
  have hj : row.val*n+col.val < n*n :=by
    simpa only [Nat.mul_comm] using
      NLARootSeedKrylovMachine.flat_index_lt n row.val col.val row.isLt col.isLt
  simpa only [NLARootSeedKrylovWordBridge.matrixWords,
    NLAMonicDivisionMachine.readComplex,NLAPolynomialDegree.readComplex] using
      hw (row.val*n+col.val) hj

theorem span_matrix (n base count source : ℕ) (s f : MachineState)
    (hf : NLARootSeedKrylovMachine.SpanFrame s f base count)
    (hsep : source+2*(n*n) ≤ base ∨ base+2*count ≤ source) :
    NLARootSeedKrylovWordBridge.matrixWords n source f.memory=
      NLARootSeedKrylovWordBridge.matrixWords n source s.memory :=by
  ext row col
  have hj : row.val*n+col.val < n*n :=by
    simpa only [Nat.mul_comm] using
      NLARootSeedKrylovMachine.flat_index_lt n row.val col.val row.isLt col.isLt
  simpa only [NLARootSeedKrylovWordBridge.matrixWords,
    NLAMonicDivisionMachine.readComplex,NLAPolynomialDegree.readComplex] using
      NLARootSeedKrylovMachine.span_read s f base count source (n*n) hf hsep
        (row.val*n+col.val) hj

theorem eta_cache {initial s : MachineState} (h : Cache initial s) :
    Cache initial (etaState s) :=h.preserved (fun _ _ => rfl)

theorem reduction_cache {initial s : MachineState} (h : Cache initial s) :
    Cache initial (reductionState initial s) :=by
  apply h.preserved
  intro i hi
  simp [reductionState,Function.update_apply,
    show i ≠ 0 by unfold cacheIndex at hi;omega,
    show i ≠ 15 by unfold cacheIndex at hi;omega,
    show i ≠ 16 by unfold cacheIndex at hi;omega,
    show i ≠ 17 by unfold cacheIndex at hi;omega,
    show i ≠ 18 by unfold cacheIndex at hi;omega,
    show i ≠ 19 by unfold cacheIndex at hi;omega,
    show i ≠ 20 by unfold cacheIndex at hi;omega,
    show i ≠ 21 by unfold cacheIndex at hi;omega,
    show i ≠ 22 by unfold cacheIndex at hi;omega]

theorem identity_fixed (n base : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hn : s.indices 0=n) (hb : s.indices 16=base) :
    ∃t f, execute NLARootSeedIdentityMachine.identityProgram t s=some f ∧
      Halted NLARootSeedIdentityMachine.identityProgram f ∧
      t ≤ 6*n*n+4*n+32 ∧ NLARootSeedIdentityMachine.Output s f ∧
      NLARootSeedKrylovWordBridge.matrixWords n base f.memory=1 :=by
  subst n
  subst base
  obtain ⟨t,f,he,hh,ht,ho⟩:=NLARootSeedIdentityMachine.identityProgram_correct s hpc
  exact ⟨t,f,he,hh,ht,ho,ho.matrix⟩

end NLARootSeedInitializedMachine
end
