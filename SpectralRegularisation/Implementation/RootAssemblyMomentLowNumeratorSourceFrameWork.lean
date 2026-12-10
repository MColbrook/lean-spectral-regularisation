module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorFactorWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentOriginalCofactorMatrixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 55000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather
  NLARootBatch.ReferenceTransport NLARootBatch.Packed
def lowFactorSourcePorts:List ℕ:=[113711,113712,114003,114352,120002,120003,120004,180000,181210,181211,181212,181213,185150,185151,186203,186215,186230,186231]
theorem low_factor_source_ports (side:Bool) {s f:MachineState} {t:ℕ} (go:execute (factorLowProgram side) t s=some f):
    ∀ i∈lowFactorSourcePorts,f.indices i=s.indices i:=by
  have ok:∀ i∈lowFactorSourcePorts,programKeepsIndex (factorLowProgram side) i:=by
    cases side <;>unfold lowFactorSourcePorts <;> simp only [List.mem_cons,List.not_mem_nil,or_false]
    all_goals intro i hi;rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;>decide +kernel
  intro i hi;exact execute_keeps_index _ _ _ _ _ (ok i hi) go

theorem cofactor_sources_after_factor {n r l t:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z}
    {s f:MachineState} (side:Bool) (run:execute (factorLowProgram side) t s=some f)
    (growth:s.indices 31≤f.indices 31) (old:∀ x,x<s.indices 31 → f.memory x=s.memory x)
    (src:AbsoluteAdjugateSources D z pick s):AbsoluteAdjugateSources D z pick f:=by
  have ix:=low_factor_source_ports side run
  refine ⟨(ix _ (by decide)).trans src.rightWidth,(ix _ (by decide)).trans src.leftWidth,?_,?_,?_,?_⟩
  · rw [ix 113711 (by decide)];exact src.rawR.trans growth
  · rw [ix 113712 (by decide)];exact src.rawL.trans growth
  · intro k i;rw [ix 113711 (by decide)];exact (matrix_entry_frame src.rawR old k i).trans (src.R k i)
  · intro i k;rw [ix 113712 (by decide)];exact (matrix_entry_frame src.rawL old i k).trans (src.L i k)
end NLARootBatch.MomentConstruction
end
