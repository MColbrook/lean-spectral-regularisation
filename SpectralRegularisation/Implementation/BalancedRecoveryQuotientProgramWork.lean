module

public import SpectralRegularisation.Implementation.FastMonicDivisionMachineWork
public import SpectralRegularisation.Implementation.ToomProductBackendWork
public import SpectralRegularisation.Implementation.RootCirclePreparationProgramWork

@[expose] public section

/-! Ordinary original p/Fo arrays to the actual monic quotient and final ABI.
All counts, quotient pointer, workspace and returned metadata are computed. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryQuotientProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def setupAssignments : List Assignment := [
  .literal 32013 0,.literal 32014 1,.literal 32015 2,
  .add 32040 16 32013,.add 32044 17 32013,
  .add 1041 32000 32014,.add 1045 32009 32014,.add 1040 33302 32013,
  .add 1044 32040 32013,.add 1047 32044 32013]

def finishAssignments (radix : ℕ) : List Assignment := [
  .mul 32017 1024 32015,.add 32041 1026 32017,.add 32042 32009 32014,
  .add 32043 1046 32013,.literal 32016 (10+67*radix),.mul 32017 1024 32016,
  .add 32044 1026 32017,.add 32003 32044 32013,
  .add 0 32009 32013,.add 16 32040 32013,.add 17 32041 32013,.add 18 32044 32013]

def sources (radix : ℕ) : List Program := [program setupAssignments,
  NLAFastMonicDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram radix),
  program (finishAssignments radix)]
def size (radix : ℕ) : ℕ := ((sources radix).map List.length).sum
def quotientProgram (radix : ℕ) : Program := chainCode (sources radix) 0 (size radix)++[.halt]
def capacity (m k : ℕ) : ℕ := NLATruncatedReciprocalMachine.workCapacity (k+1) ((m+1)-k)
def workBase (m k B : ℕ) : ℕ := B+2*(k+1)+2*(m+1)
def workspaceEnd (radix m k B : ℕ) : ℕ := workBase m k B+(10+67*radix)*capacity m k
def rootClock (radix m k : ℕ) : ℕ :=
  let P:=capacity m k
  let K:=Nat.clog 2 (max (k+1) ((m+1)-k))
  K*(2*NLAToomRootExecution.rootClock radix P+48*P+102)+
    2*NLAToomRootExecution.rootClock radix P+95*P+52*(m+1)+11*((m+1)-k)+23*(k+1)+3*K+391
def privateIndices : List ℕ := [32003,32013,32014,32015,32016,32017,32040,32041,32042,32043,32044]

theorem setup_values (m k psrc qsrc B : ℕ) (s : MachineState)
    (hm : s.indices 32000=m) (hk : s.indices 32009=k) (hp : s.indices 33302=psrc)
    (hq : s.indices 16=qsrc) (hB : s.indices 17=B) :
    let t:=run setupAssignments {s with pc:=0}
    t.indices 1041=m+1 ∧ t.indices 1045=k+1 ∧ t.indices 1040=psrc ∧
      t.indices 1044=qsrc ∧ t.indices 1047=B ∧ t.indices 32040=qsrc ∧
      t.indices 32013=0 ∧ t.indices 32014=1 ∧ t.indices 32015=2 ∧
      t.memory=s.memory ∧ t.registers=s.registers := by
  simp [setupAssignments,run,applyAssignment,destination,value,hm,hk,hp,hq,hB]

theorem finish_values (radix m k qsrc B P L : ℕ) (s : MachineState)
    (hP : s.indices 1024=P) (hW : s.indices 1026=workBase m k B) (hL : s.indices 1046=L)
    (hq : s.indices 32040=qsrc) (hk : s.indices 32009=k)
    (hz : s.indices 32013=0) (ho : s.indices 32014=1) (ht : s.indices 32015=2) :
    let t:=run (finishAssignments radix) {s with pc:=0}
    t.indices 0=k ∧ t.indices 16=qsrc ∧ t.indices 17=workBase m k B+2*P ∧
      t.indices 18=workBase m k B+(10+67*radix)*P ∧
      t.indices 32040=qsrc ∧ t.indices 32041=workBase m k B+2*P ∧
      t.indices 32042=k+1 ∧ t.indices 32043=L ∧
      t.indices 32044=workBase m k B+(10+67*radix)*P ∧
      t.indices 32003=workBase m k B+(10+67*radix)*P ∧
      t.memory=s.memory ∧ t.registers=s.registers := by
  simp [finishAssignments,run,applyAssignment,destination,value,hP,hW,hL,hq,hk,hz,ho,ht,Nat.mul_comm]

theorem assignment_frame (radix : ℕ) (args : List Assignment)
    (hArgs : args=setupAssignments ∨ args=finishAssignments radix)
    (s : MachineState) (i : ℕ) (hi : 1053 ≤ i) (hn : i∉privateIndices) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  rcases hArgs with rfl|rfl
  · simp [setupAssignments] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [privateIndices,destination] <;> omega
  · simp [finishAssignments] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [privateIndices,destination] <;> omega

theorem quotient_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=size radix) :
    Halted (quotientProgram radix) s := by
  have h:=instruction_at_prefix (chainCode (sources radix) 0 (size radix)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,quotientProgram,hpc,size] using h

theorem quotient_trace_executes (radix : ℕ) (s t : MachineState) (ticks : ℕ)
    (h : ChainExecution (sources radix) s ticks t) :
    execute (quotientProgram radix) ticks {s with pc:=0}=some {t with pc:=size radix} := by
  have he:=chainExecution_compile h [] [.halt] (size radix)
  simpa [quotientProgram,sources] using he

end NLABalancedRecoveryQuotientProgram
end
