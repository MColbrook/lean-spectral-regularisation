module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideBanksWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllCoefficientsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode
def queryHeaderArgs(side:Bool):List Assignment:=[
  .literal 193233 1,.literal 193235 2,.literal 193236 1681,.literal 193237 0,
  .mul 193238 190453 187500,.mul 193238 193238 193235,.add 193229 (targetCoefficientsPort side) 193238,
  .mul 193238 193238 187500,.add 193140 (targetGramPort side) 193238,.add 193141 187500 193237,
  .sub 193238 187500 193233,.mul 193238 193238 193235,.add 193185 193229 193238,
  .add 193173 190490 193237,.mul 193174 (if side then 187440 else 187430) 190379,.mul 193175 191410 190379,
  .add 193225 190302 193233,.mul 193225 193225 193236,.add 193242 193225 193233,
  .literal 193240 0,.literal 193241 0,.literal 193221 0,.add 193170 31 193237,.add 191400 31 193237]
def queryHeaderDst:List ℕ:=[193233,193235,193236,193237,193238,193229,193140,193141,193185,193173,193174,193175,193225,193242,193240,193241,193221,193170,191400]
theorem query_header_args(side:Bool)(a:MachineState):
    let f:=run (queryHeaderArgs side) a
    let t:=a.indices 190453
    let m:=a.indices 187500
    let C:=a.indices (targetCoefficientsPort side)+2*(t*m)
    let G:=a.indices (targetGramPort side)+2*(t*m*m)
    let groups:=(a.indices 190302+1)*1681
    f.indices 193229=C ∧ f.indices 193140=G ∧ f.indices 193141=m ∧ f.indices 193185=C+2*(m-1) ∧
      f.indices 193173=a.indices 190490 ∧ f.indices 193174=a.indices (if side then 187440 else 187430)*a.indices 190379 ∧
      f.indices 193175=a.indices 191410*a.indices 190379 ∧ f.indices 193225=groups ∧ f.indices 193242=groups+1 ∧
      f.indices 193240=0 ∧ f.indices 193241=0 ∧ f.indices 193221=0 ∧ f.indices 193170=a.indices 31 ∧ f.indices 191400=a.indices 31 ∧
      (∀ j,j∉queryHeaderDst → f.indices j=a.indices j):=by
  intro f t m C G groups
  have keep(j:ℕ)(outside:j∉queryHeaderDst):f.indices j=a.indices j:=by
    apply run_index_outside (queryHeaderArgs side) a j
    intro op hit bad
    have safe:j∉(queryHeaderArgs side).map destination:=by
      simp [queryHeaderArgs,destination];simp [queryHeaderDst] at outside;tauto
    exact safe (List.mem_map.mpr ⟨op,hit,bad.symm⟩)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,keep⟩ <;>cases side <;>
    simp [C,G,groups,t,m,f,queryHeaderArgs,targetCoefficientsPort,targetGramPort,run,applyAssignment,destination,value] <;>ring
end NLARootBatch.LocalTarget
end
