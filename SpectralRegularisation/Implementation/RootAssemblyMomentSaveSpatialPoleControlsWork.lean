module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorPolesWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentStartObservedSpatialScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000
namespace NLARootBatch.MomentConstruction
open NLARealRegisterFrames NLARootBatch.MomentGeometry DeterministicSpectralRegularisation NLANaturalIndexCode
def savedPolePort(side:Bool):ℕ:=if side then 192181 else 192180
def spatialPersistentPorts:List ℕ:=spatialSourcePorts++[192180,192181]
theorem gather_spatial_source_controls (side:Bool){a f:MachineState}{t:ℕ}(ex:execute (fetchLowNumerator side) t a=some f):
    (∀i∈spatialPersistentPorts,f.indices i=a.indices i) ∧ ∀i∈[187464,187465,187466],f.registers i=a.registers i:=by
  constructor
  · have ok:avoidsIndexSet (fetchLowNumerator side) spatialPersistentPorts.contains:=by cases side <;>unfold avoidsIndexSet <;>decide +kernel
    intro i hi;exact index_set_frame _ _ ok ex (by simpa using hi)
  · intro i hi;apply execute_keeps_real _ _ _ _ _ _ ex
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;>cases side <;>unfold programKeepsReal <;>decide +kernel

def savePolePointer(side:Bool):List Assignment:=[.literal 192182 0,.add (savedPolePort side) 181231 192182]
theorem save_pole_pointer (side:Bool)(a:MachineState)(pc:a.pc=0):
    let f:=run (savePolePointer side) a
    execute (program (savePolePointer side)) 2 a=some f ∧ Halted (program (savePolePointer side)) f ∧
      f.indices (savedPolePort side)=a.indices 181231 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i≠savedPolePort side → i≠192182 → f.indices i=a.indices i:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct (savePolePointer side) a pc
  refine ⟨ex,hh,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases side <;>simp [f,savePolePointer,savedPolePort,run,applyAssignment,destination,value]
  · intro i no a0;cases side <;>simp only [savedPolePort,ite_false,ite_true,Bool.false_eq_true] at no <;>simp [f,savePolePointer,savedPolePort,run,applyAssignment,destination,value,Function.update_apply,no,a0] <;>tauto
end NLARootBatch.MomentConstruction
end
