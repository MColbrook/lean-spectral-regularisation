module

public import SpectralRegularisation.Implementation.RootBatchReferenceIndexBranchWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAPolynomialDegree
def atlasBasePort (side:Bool):ℕ:=if side then 192133 else 192130
def atlasStridePort (side:Bool):ℕ:=atlasBasePort side+1
def localAtlasAddress (side reverse:Bool)(a:MachineState):ℕ:=
  a.indices (atlasBasePort side)+2*(a.indices (if reverse then 191625 else 191624)*a.indices (atlasStridePort side)+a.indices (if reverse then 191624 else 191625))
def localAtlasArgs (side reverse:Bool):List Assignment:=[
 .literal 191631 1,.mul 191632 (if reverse then 191625 else 191624) (atlasStridePort side),
 .add 191632 191632 (if reverse then 191624 else 191625),.add 191633 (atlasBasePort side) 191632,
 .add 191633 191633 191632,.add 191634 191633 191631,.add 191635 191626 191631]
theorem local_atlas_args (side reverse:Bool)(a:MachineState):
  let f:=run (localAtlasArgs side reverse) a
  f.indices 191633=localAtlasAddress side reverse a ∧ f.indices 191634=localAtlasAddress side reverse a+1 ∧
    f.indices 191626=a.indices 191626 ∧ f.indices 191635=a.indices 191626+1 ∧
    ∀ j,j∉[191631,191632,191633,191634,191635] → f.indices j=a.indices j:=by
  intro f;refine ⟨?_,?_,?_,?_,?_⟩ <;> first | (intro j h;simp at h;cases side <;> cases reverse <;>
    simp [f,localAtlasArgs,run,applyAssignment,value,destination,Function.update_apply,h]) |
    (cases side <;> cases reverse <;>simp [f,localAtlasArgs,localAtlasAddress,atlasBasePort,atlasStridePort,run,applyAssignment,value,destination,two_mul,Nat.add_assoc])
def localAtlasCopy (reverse:Bool):Program:=[.literal 191630 0 1,.read 191631 191633 2,.read 191632 191634 3,
  (if reverse then .sub 191632 191630 191632 4 else .add 191632 191630 191632 4),
  .write 191626 191631 5,.write 191635 191632 6,.halt]
def atlasImag(reverse:Bool)(v:ℝ):ℝ:=if reverse then -v else v
def copiedAtlas (reverse:Bool)(a:MachineState):MachineState:=
 {a with
  pc:=6,
  registers:=Function.update (Function.update (Function.update a.registers 191630 0) 191631 (a.memory (a.indices 191633))) 191632 (atlasImag reverse (a.memory (a.indices 191634))),
  memory:=Function.update (Function.update a.memory (a.indices 191626) (a.memory (a.indices 191633))) (a.indices 191635) (atlasImag reverse (a.memory (a.indices 191634)))}
theorem local_atlas_copy (reverse:Bool)(a:MachineState)(pc:a.pc=0):
  execute (localAtlasCopy reverse) 6 a=some (copiedAtlas reverse a) ∧ Halted (localAtlasCopy reverse) (copiedAtlas reverse a):=by
  cases reverse <;> constructor <;> first | rfl |
    (simp [execute,step,localAtlasCopy,copiedAtlas,atlasImag,pc];try (funext k;by_cases e:k=191632 <;> simp_all))
def readAtlasEntry (side reverse:Bool):=sequenceProgram (program (localAtlasArgs side reverse)) (localAtlasCopy reverse)
theorem read_atlas_entry (side reverse:Bool)(a:MachineState)(pc:a.pc=0):
  ∃ f,execute (readAtlasEntry side reverse) 14 a=some f ∧ Halted (readAtlasEntry side reverse) f ∧
    readComplex f.memory (a.indices 191626) 0=(if reverse then star (readComplex a.memory (localAtlasAddress side reverse a) 0) else readComplex a.memory (localAtlasAddress side reverse a) 0) ∧
    (∀ z,z≠a.indices 191626 → z≠a.indices 191626+1 → f.memory z=a.memory z) ∧
    (∀ q,q∉[191631,191632,191633,191634,191635] → f.indices q=a.indices q) ∧
    ∀ q,q∉[191630,191631,191632] → f.registers q=a.registers q:=by
  obtain ⟨a1,ha,_⟩:=program_correct (localAtlasArgs side reverse) a pc
  let b:={run (localAtlasArgs side reverse) a with pc:=0}
  obtain ⟨p,pi,d,di,ix⟩:=local_atlas_args side reverse a
  obtain ⟨go,hg⟩:=local_atlas_copy reverse b rfl
  let f:=relocateState (program (localAtlasArgs side reverse)).length (copiedAtlas reverse b)
  have bm:b.memory=a.memory:=run_memory _ _
  have br:b.registers=a.registers:=run_reals _ _
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ a1 ha go,halted_sequence _ _ _ hg,?_,?_,ix,?_⟩
  · cases reverse <;> apply Complex.ext <;> simp [f,relocateState,copiedAtlas,readComplex,b,atlasImag,p,pi,d,di,run_memory]
  · intro z hq hr
    change (Function.update (Function.update b.memory (b.indices 191626) _) (b.indices 191635) _) z=a.memory z
    rw [show b.indices 191626=_ from d,show b.indices 191635=_ from di,Function.update_of_ne hr,Function.update_of_ne hq,bm]
  · intro q safe;simp at safe
    simp [f,relocateState,copiedAtlas,Function.update_apply,safe,br]
end NLARootBatch.MomentGeometry
end
