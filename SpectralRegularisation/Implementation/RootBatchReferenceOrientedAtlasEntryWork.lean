module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadAtlasEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAPolynomialDegree
def orientedAtlasEntry (side:Bool):=IndexTest.code 191622 191623 (readAtlasEntry side true) (readAtlasEntry side false)
def orientedAtlasValue (side:Bool)(a:MachineState):ℂ:=if a.indices 191622<a.indices 191623 then
  star (readComplex a.memory (localAtlasAddress side true a) 0) else readComplex a.memory (localAtlasAddress side false a) 0
structure AtlasFrame (a f:MachineState):Prop where
  memory:∀ z,z≠a.indices 191626 → z≠a.indices 191626+1 → f.memory z=a.memory z
  ix:∀ q,q∉[191631,191632,191633,191634,191635] → f.indices q=a.indices q
  reals:∀ q,q∉[191630,191631,191632] → f.registers q=a.registers q
theorem oriented_atlas_entry (side:Bool)(a:MachineState)(pc:a.pc=0):
  ∃ f,execute (orientedAtlasEntry side) 15 a=some f ∧ Halted (orientedAtlasEntry side) f ∧
    readComplex f.memory (a.indices 191626) 0=orientedAtlasValue side a ∧ AtlasFrame a f:=by
  let b:MachineState:={a with pc:=0}
  by_cases yes:a.indices 191622<a.indices 191623
  · obtain ⟨f,go,hf,out,mem,idx,reals⟩:=read_atlas_entry side true b rfl
    obtain ⟨run,halt⟩:=IndexTest.take_true 191622 191623 _ (readAtlasEntry side false) a f 14 pc yes go hf
    exact ⟨_,run,halt,by simpa only [orientedAtlasValue,ite_eq_left yes,ite_true,b,localAtlasAddress,relocateState] using out,⟨mem,idx,reals⟩⟩
  · obtain ⟨f,go,hf,out,mem,idx,reals⟩:=read_atlas_entry side false b rfl
    obtain ⟨run,halt⟩:=IndexTest.take_false 191622 191623 (readAtlasEntry side true) _ a f 14 pc (le_of_not_gt yes) go hf
    exact ⟨_,run,halt,by simpa only [orientedAtlasValue,ite_eq_right yes,ite_false,Bool.false_eq_true,b,localAtlasAddress,relocateState] using out,⟨mem,idx,reals⟩⟩
def zeroAtlasEntry:Program:=[.indexLiteral 191631 1 1,.indexAdd 191635 191626 191631 2,.literal 191630 0 3,.write 191626 191630 4,.write 191635 191630 5,.halt]
def zeroedAtlas(a:MachineState):MachineState:=
 {a with
  pc:=5
  indices:=Function.update (Function.update a.indices 191631 1) 191635 (a.indices 191626+1)
  registers:=Function.update a.registers 191630 0
  memory:=Function.update (Function.update a.memory (a.indices 191626) 0) (a.indices 191626+1) 0}
theorem zero_atlas_entry(a:MachineState)(pc:a.pc=0):
  ∃ f,execute zeroAtlasEntry 5 a=some f ∧ Halted zeroAtlasEntry f ∧ readComplex f.memory (a.indices 191626) 0=0 ∧ AtlasFrame a f:=by
  refine ⟨zeroedAtlas a,?_,rfl,?_,⟨?_,?_,?_⟩⟩
  · simp [execute,step,zeroAtlasEntry,zeroedAtlas,pc]
  · apply Complex.ext <;>simp [zeroedAtlas,readComplex]
  · intro z lo hi;simp [zeroedAtlas,Function.update_of_ne lo,Function.update_of_ne hi]
  · intro q keep;simp at keep;simp [zeroedAtlas,Function.update_apply,keep]
  · intro q keep;simp at keep;simp [zeroedAtlas,Function.update_apply,keep]
end NLARootBatch.MomentGeometry
end
