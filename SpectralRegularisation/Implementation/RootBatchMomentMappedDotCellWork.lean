module

public import SpectralRegularisation.Implementation.RootBatchMomentIntegerCellWork
public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAPolynomialDegree
def mappedDotCellArguments : List Assignment := [
  .literal 185360 2,.literal 185361 1,
  .mul 185362 185359 185353,.add 185362 185362 185354,.mul 185362 185362 185360,
  .add 185363 185352 185362,.add 185364 185363 185361,
  .mul 185365 185241 185360,.add 185366 185356 185365,.add 185367 185366 185361,
  .mul 185368 185359 185360,.add 185369 185357 185368,.add 185370 185369 185361,
  .add 185371 185358 185368,.add 185372 185371 185361]
def mappedDotFeatureAddress (a : MachineState) := a.indices 185352+2*(a.indices 185359*a.indices 185353+a.indices 185354)
def mappedDotProductAddress (a : MachineState) := a.indices 185356+2*a.indices 185241
def mappedDotLeftAddress (a : MachineState) := a.indices 185357+2*a.indices 185359
def mappedDotRightAddress (a : MachineState) := a.indices 185358+2*a.indices 185359
def mappedDotCopy : Program := [.literal 185380 0 1,.read 185381 185363 2,.read 185382 185364 3,
  .read 185383 185366 4,.read 185384 185367 5,.sub 185382 185380 185382 6,
  .write 185369 185381 7,.write 185370 185382 8,.write 185371 185383 9,.write 185372 185384 10,.halt]
def afterMappedDotCopy (a : MachineState) : MachineState :=
  {a with
    pc:=10,
    registers:=(Function.update (Function.update (Function.update (Function.update (Function.update
      a.registers 185380 0) 185381 (a.memory (a.indices 185363)))
      185382 (-a.memory (a.indices 185364))) 185383 (a.memory (a.indices 185366)))
      185384 (a.memory (a.indices 185367))),
    memory:=(Function.update (Function.update (Function.update (Function.update a.memory
      (a.indices 185369) (a.memory (a.indices 185363)))
      (a.indices 185370) (-a.memory (a.indices 185364)))
      (a.indices 185371) (a.memory (a.indices 185366)))
      (a.indices 185372) (a.memory (a.indices 185367)))}
def mappedDotCell := sequenceProgram (program mappedDotCellArguments) mappedDotCopy
theorem mapped_dot_copy (a : MachineState) (pc : a.pc=0) :
    execute mappedDotCopy 10 a=some (afterMappedDotCopy a) ∧ Halted mappedDotCopy (afterMappedDotCopy a) := by
  constructor
  · simp [execute,step,mappedDotCopy,afterMappedDotCopy,pc]
    funext k
    by_cases h1 : k=185382 <;> by_cases h2 : k=185383 <;> by_cases h3 : k=185384 <;> simp_all
  · rfl
/-- Copy a supported feature/product pair, after decoding its inverse-map row. -/
theorem mapped_dot_cell (a : MachineState) (pc : a.pc=0)
    (apart : a.indices 185357+2≤a.indices 185358) :
    ∃ f,execute mappedDotCell 26 a=some f ∧ Halted mappedDotCell f ∧
      readComplex f.memory (mappedDotLeftAddress a) 0=star (readComplex a.memory (mappedDotFeatureAddress a) 0) ∧
      readComplex f.memory (mappedDotRightAddress a) 0=readComplex a.memory (mappedDotProductAddress a) 0 ∧
      (∀ x,x≠mappedDotLeftAddress a → x≠mappedDotLeftAddress a+1 →
        x≠mappedDotRightAddress a → x≠mappedDotRightAddress a+1 → f.memory x=a.memory x) ∧
      (∀ k,k<185360 ∨ 185373≤k → f.indices k=a.indices k) ∧
      (∀ k,k<185380 ∨ 185385≤k → f.registers k=a.registers k) := by
  obtain ⟨setup,hs,_⟩ := program_correct mappedDotCellArguments a pc
  let c := {run mappedDotCellArguments a with pc:=0}
  have cfg : c.indices 185363=mappedDotFeatureAddress a ∧ c.indices 185364=mappedDotFeatureAddress a+1 ∧
      c.indices 185366=mappedDotProductAddress a ∧ c.indices 185367=mappedDotProductAddress a+1 ∧
      c.indices 185369=mappedDotLeftAddress a ∧ c.indices 185370=mappedDotLeftAddress a+1 ∧
      c.indices 185371=mappedDotRightAddress a ∧ c.indices 185372=mappedDotRightAddress a+1 := by
    simp [c,mappedDotCellArguments,mappedDotFeatureAddress,mappedDotProductAddress,mappedDotLeftAddress,
      mappedDotRightAddress,run,applyAssignment,destination,value,Nat.mul_comm]
  rcases cfg with ⟨u,ui,x,xi,l,li,r,ri⟩
  have cm : c.memory=a.memory := run_memory _ _
  have sep : mappedDotLeftAddress a+2≤mappedDotRightAddress a := by
    unfold mappedDotLeftAddress mappedDotRightAddress;omega
  obtain ⟨copy,hc⟩ := mapped_dot_copy c rfl
  let f := relocateState (program mappedDotCellArguments).length (afterMappedDotCopy c)
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ setup hs copy,halted_sequence _ _ _ hc,?_,?_,?_,?_,?_⟩
  · apply Complex.ext <;>
      simp [f,relocateState,afterMappedDotCopy,readComplex,u,ui,x,xi,l,li,r,ri,cm,
        Function.update_of_ne (show mappedDotLeftAddress a≠mappedDotRightAddress a by omega),
        Function.update_of_ne (show mappedDotLeftAddress a≠mappedDotRightAddress a+1 by omega),
        Function.update_of_ne (show mappedDotLeftAddress a+1≠mappedDotRightAddress a by omega),
        Function.update_of_ne (show mappedDotLeftAddress a+1≠mappedDotRightAddress a+1 by omega)]
  · apply Complex.ext <;> simp [f,relocateState,afterMappedDotCopy,readComplex,u,ui,x,xi,l,li,r,ri,cm]
  · intro y hl hli hr hri
    simp [f,relocateState,afterMappedDotCopy,l,li,r,ri,cm,Function.update_of_ne hl,
      Function.update_of_ne hli,Function.update_of_ne hr,Function.update_of_ne hri]
  · intro k hk
    change (run mappedDotCellArguments a).indices k=a.indices k
    apply run_index_outside
    intro ins member equal
    have all : mappedDotCellArguments.all (fun q=>decide (185360≤destination q ∧ destination q<185373))=true := by decide +kernel
    have bounds := of_decide_eq_true ((List.all_eq_true.mp all) ins member)
    omega
  · intro k hk
    change (afterMappedDotCopy c).registers k=a.registers k
    simp only [afterMappedDotCopy,Function.update_of_ne (show k≠185380 by omega),
      Function.update_of_ne (show k≠185381 by omega),Function.update_of_ne (show k≠185382 by omega),
      Function.update_of_ne (show k≠185383 by omega),Function.update_of_ne (show k≠185384 by omega)]
    exact congrFun (run_reals mappedDotCellArguments a) k
#print axioms mapped_dot_copy
#print axioms mapped_dot_cell
end NLARootBatch.MomentConstruction
end
