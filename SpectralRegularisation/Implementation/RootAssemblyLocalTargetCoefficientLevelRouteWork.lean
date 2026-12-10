module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLevelCoefficientsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSweepRadixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLANaturalIndexCode
def coefficientLevelArgs:List Assignment:=[.literal 191401 0,.literal 193225 1681,.literal 193228 4,
  .mul 193230 190345 193225,.mul 191400 193230 193228,.add 191400 193170 191400,
  .mul 193230 193230 191410,.mul 193230 193230 190379,.add 193230 193230 193230,
  .add 191420 193229 193230]
def levelOutput (base M s h:ℕ):ℕ:=base+2*((h*1681)*(M*s))
def routeLevelKept(j:ℕ):Prop:=j∉[191401,193225,193228,193230,191400,191420]
instance(j:ℕ):Decidable (routeLevelKept j):=inferInstanceAs (Decidable (j∉(_ : List ℕ)))
theorem route_coefficient_level (a:MachineState):
    let c:=run coefficientLevelArgs a
    c.indices 191401=0 ∧ c.indices 193225=1681 ∧
      c.indices 191400=a.indices 193170+4*(a.indices 190345*1681) ∧
      c.indices 191420=levelOutput (a.indices 193229) (a.indices 191410) (a.indices 190379) (a.indices 190345) ∧
      (∀ q,routeLevelKept q → c.indices q=a.indices q):=by
  intro c
  have frame(j:ℕ)(out:routeLevelKept j):c.indices j=a.indices j:=by
    apply run_index_outside coefficientLevelArgs a j
    intro op hit eq
    have safe:j∉coefficientLevelArgs.map destination:=by simp [coefficientLevelArgs,destination];simp [routeLevelKept] at out;tauto
    exact safe (List.mem_map.mpr ⟨op,hit,eq.symm⟩)
  refine ⟨?_,?_,?_,?_,frame⟩ <;>simp [c,coefficientLevelArgs,run,applyAssignment,destination,value,levelOutput] <;>ring
end NLARootBatch.LocalTarget
end
