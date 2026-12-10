module

public import SpectralRegularisation.Implementation.RootCirclePreparationExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryAffineCacheWork

@[expose] public section

/-! Versioned backward affine wrapper. Root's original parent pointer33302 is
never written; parent degree/source are saved in factor-owned32048/32047. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryBackProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLABalancedRecoveryAffineCache

def setupAssignments : List Assignment := [
  .literal 32013 0,.add 32048 32000 32013,.add 32047 32002 32013,
  .add 32000 32009 32013,.add 32002 16 32013,.add 32003 17 32013]

def restoreAssignments : List Assignment := [
  .literal 32013 0,.add 32000 32048 32013,.add 32002 32047 32013]

def sources (radix : ℕ) : List Program := [program setupAssignments,transformProgram,
  NLARootCirclePreparationProgram.preparationProgram radix,transformProgram,program restoreAssignments]

def size (radix : ℕ) : ℕ := ((sources radix).map List.length).sum

def backProgram (radix : ℕ) : Program := chainCode (sources radix) 0 (size radix)++[.halt]

def backPolynomial (k : ℕ) (c : ℂ) (r : ℝ) (p : Polynomial ℂ) : Polynomial ℂ :=
  NLARootCircleNormalizationMath.normalizedCircle k (-c*(r⁻¹:ℝ)) r⁻¹ p

def privateIndices : List ℕ := NLARootCirclePreparationData.indexScratch++[32000,32047,32048]

theorem setup_values (m parentSource k source arena : ℕ) (s : MachineState)
    (hm : s.indices 32000=m) (hp : s.indices 32002=parentSource) (hk : s.indices 32009=k)
    (hs : s.indices 16=source) (hA : s.indices 17=arena) :
    let t:=run setupAssignments {s with pc:=0}
    t.indices 32048=m ∧ t.indices 32047=parentSource ∧ t.indices 32000=k ∧
      t.indices 32002=source ∧ t.indices 32003=arena ∧
      t.memory=s.memory ∧ t.registers=s.registers := by
  simp [setupAssignments,run,applyAssignment,destination,value,hm,hp,hk,hs,hA]

theorem restore_values (m parentSource : ℕ) (s : MachineState)
    (hm : s.indices 32048=m) (hp : s.indices 32047=parentSource) :
    let t:=run restoreAssignments {s with pc:=0}
    t.indices 32000=m ∧ t.indices 32002=parentSource ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      t.indices 16=s.indices 16 ∧ t.indices 17=s.indices 17 ∧ t.indices 32003=s.indices 32003 := by
  simp [restoreAssignments,run,applyAssignment,destination,value,hm,hp]

theorem assignment_frame (args : List Assignment) (hArgs : args=setupAssignments ∨ args=restoreAssignments)
    (s : MachineState) (i : ℕ) (hi : i∉privateIndices) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  rcases hArgs with rfl|rfl
  · simp [setupAssignments] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp_all [privateIndices,NLARootCirclePreparationData.indexScratch,destination]
  · simp [restoreAssignments] at ha
    rcases ha with rfl|rfl|rfl <;>
      simp_all [privateIndices,NLARootCirclePreparationData.indexScratch,destination]

theorem back_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=size radix) :
    Halted (backProgram radix) s := by
  have h:=instruction_at_prefix (chainCode (sources radix) 0 (size radix)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,backProgram,hpc,size] using h

theorem back_trace_executes (radix : ℕ) (s t : MachineState) (ticks : ℕ)
    (h : ChainExecution (sources radix) s ticks t) :
    execute (backProgram radix) ticks {s with pc:=0}=some {t with pc:=size radix} := by
  have he:=chainExecution_compile h [] [.halt] (size radix)
  simpa [backProgram,sources] using he

end NLABalancedRecoveryBackProgram
end
