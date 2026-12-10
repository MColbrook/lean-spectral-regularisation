module

public import SpectralRegularisation.Implementation.RootAssemblyMomentOpenProductSlotWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialReaderFrontierWork
public import SpectralRegularisation.Implementation.RootBatchMomentSourceProductWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexSetFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 4500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARealRegisterFrames NLANaturalIndexCode NLARootBatch.Packed NLABalancedRecoveryStageSequence
def productControlPorts:List ℕ:=[187463,190345,190365,190425,190490,190491,190492,190520,190521,190522,190523,190524,
  191110,191111,191112,192180,192181,192184,192185,192200,192201,192202,192203,192204,192205,192206,
  192220,192221,192222,192223,192224,192225,192300,192301,192302]
def productControlReals:List ℕ:=[187464,187465,187466,190368]
theorem moment_product_controls {a f:MachineState}{t:ℕ}(ex:execute sourceMomentProduct t a=some f):
    (∀i∈productControlPorts,f.indices i=a.indices i) ∧ ∀i∈productControlReals,f.registers i=a.registers i:=by
  constructor
  · have ok:avoidsIndexSet sourceMomentProduct productControlPorts.contains:=by unfold avoidsIndexSet;decide +kernel
    intro i hi;exact index_set_frame _ _ ok ex (by simpa using hi)
  · intro i hi;apply execute_keeps_real _ _ _ _ _ _ ex
    simp only [productControlReals,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;>unfold programKeepsReal <;>decide +kernel

def routeFeatureProduct:List Assignment:=[.literal 192209 2,.mul 192208 190345 192204,.add 192208 192208 190521,
  .mul 192208 192208 192204,.mul 192208 192208 192302,.mul 192208 192209 192208,.add 191110 192300 192208,
  .literal 192209 0,.add 191111 192205 192209]
theorem route_feature_product (a:MachineState)(pc:a.pc=0):
    let f:=run routeFeatureProduct a
    execute (program routeFeatureProduct) 9 a=some f ∧ Halted (program routeFeatureProduct) f ∧
      f.indices 191110=a.indices 192300+2*(((a.indices 190345*a.indices 192204+a.indices 190521)*a.indices 192204)*a.indices 192302) ∧
      f.indices 191111=a.indices 192205 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i∉[192209,192208,191110,191111] → f.indices i=a.indices i:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct routeFeatureProduct a pc
  refine ⟨ex,hh,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,routeFeatureProduct,run,applyAssignment,destination,value]
  · simp [f,routeFeatureProduct,run,applyAssignment,destination,value]
  · intro i hi;apply run_index_outside
    intro op mem eq;have good:i∉routeFeatureProduct.map destination:=by simp [routeFeatureProduct,destination] at hi ⊢;omega
    exact good (List.mem_map.mpr ⟨op,mem,eq.symm⟩)
end NLARootBatch.MomentConstruction
end
