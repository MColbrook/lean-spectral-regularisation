module

public import SpectralRegularisation.Implementation.RootBatchReferenceQueryRegionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 240000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LocalTarget NLANaturalIndexCode
structure SavedHierarchy {k:ℕ}(side:Bool)(x:Fin k→ℂ)(T start live floor:ℕ)(a:MachineState):Prop where
  data : ∃old:MachineState,QuerySource x T start live old ∧ HierarchyFloor start floor old ∧ live≤a.indices 31 ∧
    (∀ i : ℕ,Nat.le floor i → Nat.lt i live → a.memory i=old.memory i) ∧
    (∀u v,(u,v)∈sourceControlPairs → a.indices (permanentGeometryPort side v)=old.indices u)
theorem save_hierarchy {k T start live floor:ℕ}{x:Fin k→ℂ}(side:Bool)(a:MachineState)(pc:a.pc=0)
    (q:QuerySource x T start live a)(low:HierarchyFloor start floor a):
    let f:=run (persistentGeometryCopies side false) a
    execute (program (persistentGeometryCopies side false)) 9 a=some f ∧ Halted (program (persistentGeometryCopies side false)) f ∧
    SavedHierarchy side x T start live floor f ∧ QuerySource x T start live f ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ ∀i,i∉(persistentGeometryCopies side false).map destination → f.indices i=a.indices i:=by
  intro f;obtain ⟨go,hf,keys,mem,re,ix⟩:=persistent_geometry_copies side false a pc
  have front:f.indices 31=a.indices 31:=ix _ (by cases side <;>decide)
  have link:∀i∈sourceGeometryPorts,f.indices i=a.indices i:=by
    intro i hi;apply ix
    simp only [sourceGeometryPorts,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with e|e|e|e|e|e|e|e <;>subst i <;>cases side <;>decide
  have live':live≤f.indices 31:=q.present.trans front.symm.le
  refine ⟨go,hf,⟨a,q,low,live',fun i _ _=>congrFun mem i,?_⟩,q.move live' (fun i _=>congrFun mem i) link,mem,re,ix⟩
  intro u v pair;exact keys u v pair
theorem SavedHierarchy.transport {k T start live floor:ℕ}{x:Fin k→ℂ}{side:Bool}{a f:MachineState}
    (b:SavedHierarchy side x T start live floor a)(up:a.indices 31≤f.indices 31)
    (mem:∀ i : ℕ,Nat.le floor i → Nat.lt i live → f.memory i=a.memory i)
    (ports:∀u v,(u,v)∈sourceControlPairs → f.indices (permanentGeometryPort side v)=a.indices (permanentGeometryPort side v)):
    SavedHierarchy side x T start live floor f:=by
  obtain ⟨old,q,lo,present,ram,saved⟩:=b.data
  exact ⟨old,q,lo,present.trans up,fun i l h=>(mem i l h).trans (ram i l h),fun u v h=>(ports u v h).trans (saved u v h)⟩
theorem SavedHierarchy.open {k T start live floor:ℕ}{x:Fin k→ℂ}{side:Bool}{a:MachineState}
    (b:SavedHierarchy side x T start live floor a)(pc:a.pc=0):
    let f:=run (persistentGeometryCopies side true) a
    execute (program (persistentGeometryCopies side true)) 9 a=some f ∧ Halted (program (persistentGeometryCopies side true)) f ∧
    QuerySource x T start live f ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i∉(persistentGeometryCopies side true).map destination → f.indices i=a.indices i:=by
  obtain ⟨old,q,lo,present,ram,saved⟩:=b.data
  exact restore_query_on_region side q lo pc saved present ram
end NLARootBatch.MomentGeometry
end
