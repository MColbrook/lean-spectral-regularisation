module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothSpatialFromInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowWithGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 240000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.LocalTarget NLARootBatch.ReferenceTransport NLARootBatch.MomentConstruction
def staticSpatialOutputs:List ℕ:=[31,190520,190522,190523,194000,194001,194002,194003,194004,194005,194006,194007,194010,194011,194012,194013,194014,194015,194016,194017,194020]
def safeSpatialGuards (ks:List ℕ):List ℕ:=ks.filter fun x=>decide (x<220000 ∧ x∉staticSpatialOutputs)
def guardedSpatialPair (ks:List ℕ):=protect allocateBothSavedSpatialSides (safeSpatialGuards ks)
theorem protect_spatial_pair {a f:MachineState}{t:ℕ}(ks:List ℕ)(go:execute allocateBothSavedSpatialSides t {a with pc:=0}=some f)(halt:Halted allocateBothSavedSpatialSides f):
    ∃g,execute (guardedSpatialPair ks) (t+7*(safeSpatialGuards ks).length) {a with pc:=0}=some g ∧ Halted (guardedSpatialPair ks) g ∧
    g.memory=f.memory ∧ (∀i∈staticSpatialOutputs,g.indices i=f.indices i) ∧
    (∀i∈safeSpatialGuards ks,g.indices i=a.indices i ∧ g.registers i=a.registers i) ∧
    (∀i,i<220000 → i∉safeSpatialGuards ks → g.indices i=f.indices i ∧ g.registers i=f.registers i):=by
  have sm(i:ℕ)(hi:i∈safeSpatialGuards ks):i<220000:=(of_decide_eq_true (List.mem_filter.mp hi).2).1
  obtain ⟨g,run,hg,mem,ix,re⟩:=protect_many (s:=a) go halt (safeSpatialGuards ks) sm
  refine ⟨g,run,hg,mem,?_,?_,?_⟩
  · intro i hi;have small:∀v∈staticSpatialOutputs,v<220000:=by decide +kernel
    have away:i∉safeSpatialGuards ks:=fun hit=>(of_decide_eq_true (List.mem_filter.mp hit).2).2 hi
    exact (ix i (small _ hi)).trans (if_neg away)
  · intro i hi;exact ⟨(ix i (sm i hi)).trans (if_pos hi),(re i (sm i hi)).trans (if_pos hi)⟩
  · intro i lo hi;exact ⟨(ix i lo).trans (if_neg hi),(re i lo).trans (if_neg hi)⟩
theorem saved_ports_are_spatial_outputs (side:Bool){u v:ℕ}(h:(u,v)∈sourceControlPairs):
    permanentGeometryPort side v∈staticSpatialOutputs:=by
  simp only [sourceControlPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with c|c|c|c|c|c|c|c <;>obtain ⟨rfl,rfl⟩:=c <;>cases side <;>decide +kernel
end NLARootBatch.MomentGeometry
end
