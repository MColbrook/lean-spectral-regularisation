module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorTargetsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.ReferenceTransport
def lowSlotBase (side:Bool):ℕ:=if side then 187440 else 187430
def saveLowResult (side:Bool):List Assignment:=[
  .literal 187449 0,.add (lowSlotBase side) 132853 187449,.add (lowSlotBase side+1) 132854 187449,
  .add (lowSlotBase side+2) 132780 187449,.add (lowSlotBase side+3) 181231 187449,.add (lowSlotBase side+4) 184205 187449]
structure LowStoredAt {n r l:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (side:Bool) (d:ℕ)
    (z:Fin n→ℂ) (pick:Selected D z) (k:ℕ) (origin f:MachineState):Prop where
  data:LowFactorTargets D levels side d z pick k origin
  span:origin.indices 31≤f.indices 31
  unchanged:∀ x,x<origin.indices 31 → f.memory x=origin.memory x
  rank:f.indices (lowSlotBase side)=k
  u:f.indices (lowSlotBase side+1)=origin.indices 132854
  h:f.indices (lowSlotBase side+2)=origin.indices 132780
  poles:f.indices (lowSlotBase side+3)=origin.indices 181231
  targets:f.indices (lowSlotBase side+4)=origin.indices 184205

theorem reserve_low_result {n r l d k:ℕ} {D:SourceData n r l} {levels:Fin n→ℕ} {z:Fin n→ℂ}
    {pick:Selected D z} {a:MachineState} (side:Bool) (pc:a.pc=0) (data:LowFactorTargets D levels side d z pick k a):
    let f:=run (saveLowResult side) a
    execute (program (saveLowResult side)) 6 a=some f ∧ Halted (program (saveLowResult side)) f ∧
      LowStoredAt D levels side d z pick k a f ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      (∀ i:ℕ, (i < lowSlotBase side ∨ lowSlotBase side+4 < i) → i≠187449 → f.indices i=a.indices i):=by
  intro f
  obtain ⟨e,h,_⟩:=program_correct (saveLowResult side) a pc
  have old:f.memory=a.memory:=run_memory _ _
  have real:f.registers=a.registers:=run_reals _ _
  have keep(i:ℕ)(far:i < lowSlotBase side ∨ lowSlotBase side+4 < i)(last:i≠187449):f.indices i=a.indices i:=by
    apply run_index_outside;intro op mem eq
    have no:i∉(saveLowResult side).map destination:=by simp [saveLowResult,destination];omega
    exact no (List.mem_map.mpr ⟨op,mem,eq.symm⟩)
  have publish:f.indices (lowSlotBase side)=a.indices 132853 ∧ f.indices (lowSlotBase side+1)=a.indices 132854 ∧
     f.indices (lowSlotBase side+2)=a.indices 132780 ∧ f.indices (lowSlotBase side+3)=a.indices 181231 ∧
     f.indices (lowSlotBase side+4)=a.indices 184205:=by cases side <;> simp [f,run,saveLowResult,lowSlotBase,applyAssignment,destination,value]
  obtain ⟨r,u,hptr,p,c⟩:=publish
  exact ⟨e,h,⟨data,(keep _ (by cases side <;>decide) (by decide)).ge,fun i _=>congrFun old i,r.trans data.storedRank,u,hptr,p,c⟩,old,real,keep⟩

theorem LowStoredAt.transport {n r l d k:ℕ} {D:SourceData n r l} {levels:Fin n→ℕ} {z:Fin n→ℂ}
    {pick:Selected D z} {side:Bool} {origin a f:MachineState} (data:LowStoredAt D levels side d z pick k origin a)
    (grow:a.indices 31≤f.indices 31) (old:∀ x,x<a.indices 31 → f.memory x=a.memory x)
    (keep:∀ j:ℕ,j≤4 → f.indices (lowSlotBase side+j)=a.indices (lowSlotBase side+j)):
    LowStoredAt D levels side d z pick k origin f:=by
  refine ⟨data.data,data.span.trans grow,fun x hx=>(old x (hx.trans_le data.span)).trans (data.unchanged x hx),?_,?_,?_,?_,?_⟩
  · exact (keep 0 (by decide)).trans data.rank
  · exact (keep 1 (by decide)).trans data.u
  · exact (keep 2 (by decide)).trans data.h
  · exact (keep 3 (by decide)).trans data.poles
  · exact (keep 4 (by decide)).trans data.targets
end NLARootBatch.MomentConstruction
end
