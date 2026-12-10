module

public import SpectralRegularisation.Implementation.StructuredInverseDFSHalfWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSNodeModelWork
public import SpectralRegularisation.Implementation.UniformGramInverseRuntimeWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSLeaf
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSNodeModel
open scoped ComplexOrder

def leafArguments : List Assignment := [.add 1300 6000 6010,.add 1301 6003 6010,.add 1302 6003 6010]

def leafSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program leafArguments,NLAUniformGramInverseRootProgram.rootProgram scheme]

def leafClock (q R N : ℕ) : ℕ := NLAUniformGramInverseRoot.rootClock q R N+5

def leafEnd (q R N base : ℕ) : ℕ := max (base+2*N*N) (NLAUniformGramInverseRoot.workspaceEnd q R N base base)

/-- The dense uniform inverse is executed only at a recursion leaf. Actual
positive definiteness proves invertibility; no inverse or pivot is supplied. -/
theorem leaf_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N w base cursor depth : ℕ) (s : MachineState)
    (h : EntryInputs N w base cursor depth s) (hInput : NodeInput N w base s.memory) :
    ∃ ticks final, ChainExecution (leafSources scheme) s ticks final ∧ ticks ≤ leafClock q R N ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory base N*NLAMatrixMemoryRefinement.readMatrix s.memory base N=1 ∧
      NLAMatrixMemoryRefinement.readMatrix s.memory base N*NLAMatrixMemoryRefinement.readMatrix final.memory base N=1 ∧
      EntryInputs N w base cursor depth final ∧
      (∀ x, x < base ∨ leafEnd q R N base ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let ready := run leafArguments {s with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct leafArguments {s with pc:=0} rfl
  have hReadyN : ready.indices 1300=N := by simp [ready,leafArguments,run,applyAssignment,value,destination,h.dimension,h.zero]
  have hReadyA : ready.indices 1301=base := by simp [ready,leafArguments,run,applyAssignment,value,destination,h.base_eq,h.zero]
  have hReadyOut : ready.indices 1302=base := by simp [ready,leafArguments,run,applyAssignment,value,destination,h.base_eq,h.zero]
  have hmReady : ready.memory=s.memory := run_memory _ _
  have hrReady : ready.registers=s.registers := run_reals _ _
  have hiReady (i : ℕ) (hlo : 6000 ≤ i) : ready.indices i=s.indices i := by
    apply run_index_outside
    simp [leafArguments,destination]
    omega
  have hUnit : IsUnit (NLAMatrixMemoryRefinement.readMatrix ready.memory base N) := by
    rw [hmReady]
    exact hInput.positive.isUnit
  obtain ⟨ticks,final,he,hh,hpc,ht,hLeft,hRight,hm,hi,hr⟩ :=
    NLAUniformGramInverseRoot.rootProgram_correct scheme hq N base base {ready with pc:=0} rfl
      hReadyN hReadyA hReadyOut hUnit
  rw [hmReady] at hLeft hRight
  have hIndex (i : ℕ) (hlo : 6000 ≤ i) : final.indices i=s.indices i :=
    (hi i (by omega)).trans (hiReady i hlo)
  have hTail := ChainExecution.cons (NLAUniformGramInverseRootProgram.rootProgram scheme) [] ready final final ticks 0 he hh (ChainExecution.nil final)
  have hAll := ChainExecution.cons (program leafArguments) _ s ready final 3 _ heArgs hhArgs hTail
  refine ⟨3+1+(ticks+1+0),final,hAll,by unfold leafClock;omega,hLeft,hRight,?_,?_,?_,?_⟩
  · exact ⟨(hIndex 6000 (by decide)).trans h.dimension,(hIndex 6004 (by decide)).trans h.width,
      (hIndex 6003 (by decide)).trans h.base_eq,(hIndex 6005 (by decide)).trans h.cursor_eq,
      (hIndex 6006 (by decide)).trans h.depth_eq,(hIndex 6001 (by decide)).trans h.stage_eq,
      (hIndex 6010 (by decide)).trans h.zero,(hIndex 6011 (by decide)).trans h.one,
      (hIndex 6012 (by decide)).trans h.two⟩
  · intro x hx
    have hOut : x < base ∨ base+2*N*N ≤ x := by dsimp [leafEnd] at hx;omega
    have hWorkspace : x < NLAUniformGramInverseRootSetup.freshBase N base base ∨
        NLAUniformGramInverseRoot.workspaceEnd q R N base base ≤ x := by
      dsimp [leafEnd,NLAUniformGramInverseRootSetup.freshBase] at *
      omega
    exact (hm x hOut hWorkspace).trans (congrFun hmReady x)
  · intro i hlo;exact hIndex i (by omega)
  · intro i hlo;exact (hr i hlo).trans (congrFun hrReady i)

end NLAStructuredInverseDFSLeaf
