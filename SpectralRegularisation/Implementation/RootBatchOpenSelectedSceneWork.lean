module

public import SpectralRegularisation.Implementation.RootBatchSaveSelectedDirectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

def sourcePort (left : Bool) (base : ℕ) :=if left then base+1 else base
def sceneArgs (left : Bool) : List Assignment:=[.literal 177020 0,.literal 177021 1,.literal 177022 2,
  .mul 177023 177022 143010,.add 177024 177010 177023,.add 177025 177024 177021,
  .add 132750 177011 177020,.add 177026 132750 177021,.add 31 177027 177020,.add 0 177003 177020,
  .add 133001 (sourcePort left 177012) 177020,.add 133002 (sourcePort left 177014) 177020,
  .add 143000 (sourcePort left 177016) 177020,.add (selectedPanel left) (sourcePort left 177018) 177020]
def sceneWords (left : Bool) : Program:=[.read 177020 177024 1,.read 177021 177025 2,.literal 177022 0 3,
  (if left then .sub 177021 177022 177021 4 else .copy 177021 177021 4),.write 132750 177020 5,.write 177026 177021 6,.halt]
def openSelectedScene (left : Bool):=sequenceProgram (program (sceneArgs left)) (sceneWords left)
def sceneWordResult (a : MachineState) (left : Bool) : MachineState:=
  let u:=a.memory (a.indices 177024)
  let v:=if left then -a.memory (a.indices 177025) else a.memory (a.indices 177025)
  {a with
    pc:=6
    registers:=Function.update (Function.update (Function.update a.registers 177020 u) 177021 v) 177022 0
    memory:=Function.update (Function.update a.memory (a.indices 132750) u) (a.indices 177026) v}
def selectedSceneInput (a : MachineState) (left : Bool) : MachineState:=
  {sceneWordResult (run (sceneArgs left) a) left with pc:=0}

/-- Load one of the two stored group directories and cofactor widths,
and make the physical node (or conjugate node) available for all groups
at the selected ordinal. Only two words in the reusable arena change. -/
theorem open_selected_scene (a : MachineState) (pc : a.pc=0) (left : Bool) :
    ∃ f,execute (openSelectedScene left) 21 a=some f ∧ Halted (openSelectedScene left) f ∧
      ({f with pc:=0} : MachineState)=selectedSceneInput a left :=by
  obtain ⟨setup,hp,_⟩:=program_correct (sceneArgs left) a pc
  let c:={run (sceneArgs left) a with pc:=0}
  have go : execute (sceneWords left) 6 c=some (sceneWordResult c left):=by
    cases left <;> simp [c,execute,step,sceneWords,sceneWordResult,Function.update_comm (show (177022:ℕ)≠177021 by decide)]
  have halt : Halted (sceneWords left) (sceneWordResult c left):=by cases left <;> rfl
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ setup hp go,halted_sequence _ _ _ halt,rfl⟩

theorem selected_scene_ports (a : MachineState) (left : Bool) :
    let c:=selectedSceneInput a left
    c.indices 0=a.indices 177003 ∧ c.indices 31=a.indices 177027 ∧ c.indices 132750=a.indices 177011 ∧
    c.indices 133001=a.indices (sourcePort left 177012) ∧ c.indices 133002=a.indices (sourcePort left 177014) ∧
    c.indices 143000=a.indices (sourcePort left 177016) ∧ c.indices (selectedPanel left)=a.indices (sourcePort left 177018) ∧
    c.indices 143010=a.indices 143010 ∧
    complexWord c.memory (c.indices 132750)=(if left then star (complexWord a.memory (a.indices 177010+2*a.indices 143010))
      else complexWord a.memory (a.indices 177010+2*a.indices 143010)) ∧
    ∀ x,x<a.indices 177011 ∨ a.indices 177011+2≤x → c.memory x=a.memory x :=by
  intro c
  have ind (left : Bool) : (run (sceneArgs left) a).indices 132750=a.indices 177011 ∧
      (run (sceneArgs left) a).indices 177026=a.indices 177011+1 ∧
      (run (sceneArgs left) a).indices 177024=a.indices 177010+2*a.indices 143010 ∧
      (run (sceneArgs left) a).indices 177025=a.indices 177010+2*a.indices 143010+1:=by
    cases left <;> simp [sceneArgs,run,applyAssignment,destination,value,sourcePort,selectedPanel]
  obtain ⟨tar,im,re0,im0⟩:=ind left
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (solve | cases left <;> simp [c,selectedSceneInput,sceneWordResult,sceneArgs,run,applyAssignment,destination,value,sourcePort,selectedPanel])
  · cases left <;> apply Complex.ext <;>
      simp [c,selectedSceneInput,sceneWordResult,sceneArgs,run,applyAssignment,destination,value,sourcePort,selectedPanel,complexWord,Complex.star_def]
  · intro x outside
    have e1 : x≠a.indices 177011:=by omega
    have e2 : x≠a.indices 177011+1:=by omega
    simp [c,selectedSceneInput,sceneWordResult,tar,im,e1,e2,run_memory]
end NLARootBatch.Packed
end
