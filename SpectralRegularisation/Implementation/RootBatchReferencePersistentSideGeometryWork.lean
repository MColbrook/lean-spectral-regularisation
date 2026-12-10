module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSourceControlsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 240000
set_option maxHeartbeats 6500000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.LocalTarget
def permanentGeometryPort (side:Bool)(temp:ℕ):ℕ:=(if side then 194010 else 194000)+(temp-193270)
def persistentGeometryCopies (side restore:Bool):List Assignment:=(.literal 194020 0)::sourceControlPairs.map fun r=>
  if restore then .add r.1 (permanentGeometryPort side r.2) 194020 else .add (permanentGeometryPort side r.2) r.1 194020
theorem persistent_geometry_copies (side restore:Bool)(a:MachineState)(pc:a.pc=0):
    let f:=run (persistentGeometryCopies side restore) a
    execute (program (persistentGeometryCopies side restore)) 9 a=some f ∧ Halted (program (persistentGeometryCopies side restore)) f ∧
    (∀u v,(u,v)∈sourceControlPairs → if restore then f.indices u=a.indices (permanentGeometryPort side v)
      else f.indices (permanentGeometryPort side v)=a.indices u) ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
    ∀i,i∉(persistentGeometryCopies side restore).map destination → f.indices i=a.indices i:=by
  intro f
  have tr:=program_correct (persistentGeometryCopies side restore) a pc
  refine ⟨tr.1,tr.2.1,?_,run_memory _ _,run_reals _ _,?_⟩
  · intro u v hit;simp only [sourceControlPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with h|h|h|h|h|h|h|h <;>obtain ⟨rfl,rfl⟩:=h <;>cases side <;>cases restore <;>
      rfl
  · intro i safe;apply run_index_outside;intro op hit eq;exact safe (List.mem_map.mpr ⟨op,hit,eq.symm⟩)
theorem restore_persistent_query {k T start live:ℕ}{x:Fin k→ℂ}{original a:MachineState}
    (side:Bool)(q:QuerySource x T start live original)(pc:a.pc=0)
    (saved:∀u v,(u,v)∈sourceControlPairs → a.indices (permanentGeometryPort side v)=original.indices u)
    (space:live≤a.indices 31)(ram:∀i,i<live → a.memory i=original.memory i):
    let f:=run (persistentGeometryCopies side true) a
    execute (program (persistentGeometryCopies side true)) 9 a=some f ∧ Halted (program (persistentGeometryCopies side true)) f ∧
      QuerySource x T start live f ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i∉(persistentGeometryCopies side true).map destination → f.indices i=a.indices i:=by
  intro f;obtain ⟨ex,h,regs,mem,re,idx⟩:=persistent_geometry_copies side true a pc
  refine ⟨ex,h,q.move (by rw [idx _ (by cases side <;> decide)];exact space) (fun i hi=>(congrFun mem i).trans (ram i hi)) ?_,mem,re,idx⟩
  intro i live
  have pair:∃j,(i,j)∈sourceControlPairs:=by
    simp only [sourceGeometryPorts,List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with h|h|h|h|h|h|h|h <;>subst i <;>
      first | exact ⟨193270,by decide⟩ | exact ⟨193271,by decide⟩ | exact ⟨193272,by decide⟩ | exact ⟨193273,by decide⟩
            | exact ⟨193274,by decide⟩ | exact ⟨193275,by decide⟩ | exact ⟨193276,by decide⟩ | exact ⟨193277,by decide⟩
  obtain ⟨t,h⟩:=pair
  exact (regs i t h).trans (saved i t h)
end NLARootBatch.MomentGeometry
end
