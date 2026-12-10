module

public import SpectralRegularisation.Implementation.StructuredInverseDFSControlStructureWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSGuards
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAStructuredInverseDFSProgram NLAStructuredInverseDFSControlStructure

theorem entry_guard_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (N w : ℕ) (s : MachineState) (hpc : s.pc=address scheme 0)
    (hN : s.indices 6000=N) (hw : s.indices 6004=w) (hTwo : s.indices 6012=2) :
    execute (controller scheme) 2 s=some
      {s with pc:=(if 2*w<N then address scheme 2 else address scheme 1),indices:=Function.update s.indices 6053 (2*w)} := by
  have h0 : (controller scheme)[address scheme 0]?=
      some (.indexMul 6053 6004 6012 (address scheme 0+1)) := by
    simpa [block] using controller_fetch scheme 0 0 (by decide) (by simp [block])
  have h1 : (controller scheme)[address scheme 0+1]?=
      some (.indexBranchLT 6053 6000 (address scheme 2) (address scheme 1)) := by
    simpa [block] using controller_fetch scheme 0 1 (by decide) (by simp [block])
  simp [execute,step,hpc,h0,h1,hN,hw,hTwo,Nat.mul_comm]

theorem return_guard_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (depth : ℕ) (s : MachineState) (hpc : s.pc=address scheme 3)
    (hDepth : s.indices 6006=depth) (hZero : s.indices 6010=0) :
    execute (controller scheme) 1 s=some
      {s with pc:=(if 0<depth then address scheme 4 else address scheme 8)} := by
  have hf : (controller scheme)[address scheme 3]?=
      some (.indexBranchLT 6010 6006 (address scheme 4) (address scheme 8)) := by
    simpa [block] using controller_fetch scheme 3 0 (by decide) (by simp [block])
  simp [execute,step,hpc,hf,hDepth,hZero]

theorem stage_guard_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (stage : ℕ) (s : MachineState) (hpc : s.pc=address scheme 5)
    (hStage : s.indices 6001=stage) (hTwo : s.indices 6012=2) :
    execute (controller scheme) 1 s=some
      {s with pc:=(if stage<2 then address scheme 6 else address scheme 7)} := by
  have hf : (controller scheme)[address scheme 5]?=
      some (.indexBranchLT 6001 6012 (address scheme 6) (address scheme 7)) := by
    simpa [block] using controller_fetch scheme 5 0 (by decide) (by simp [block])
  simp [execute,step,hpc,hf,hStage,hTwo]

theorem controller_halted {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hpc : s.pc=address scheme 8) : Halted (controller scheme) s := by
  change (controller scheme)[s.pc]?=some .halt
  rw [hpc]
  simpa [block] using controller_fetch scheme 8 0 (by decide) (by simp [block])

end NLAStructuredInverseDFSGuards
