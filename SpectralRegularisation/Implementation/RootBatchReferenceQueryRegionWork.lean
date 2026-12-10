module

public import SpectralRegularisation.Implementation.RootBatchReferencePersistentSideGeometryWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCurrentQueryGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LocalTarget NLARootBatch.MomentConstruction NLANaturalIndexCode
structure HierarchyFloor (start floor:ℕ)(a:MachineState):Prop where
  levels : floor≤start
  paths : floor≤a.indices 190340
  ordinals : floor≤a.indices 190544
theorem move_query_on_region {k T start live floor:ℕ}{x:Fin k→ℂ}{a f:MachineState}(q:QuerySource x T start live a)
    (low:HierarchyFloor start floor a)(top:live≤f.indices 31)
    (ram:∀ i : ℕ, Nat.le floor i → Nat.lt i live → f.memory i=a.memory i)(idx:∀i∈sourceGeometryPorts,f.indices i=a.indices i):
    QuerySource x T start live f:=by
  have path:=idx 190340 (by decide);have ord:=idx 190544 (by decide)
  refine ⟨top,(idx _ (by decide)).trans q.dimension,(idx _ (by decide)).trans q.maxDepth,(idx _ (by decide)).trans q.stride,
    (idx _ (by decide)).trans q.startAddr,(idx _ (by decide)).trans q.depth,(idx _ (by decide)).trans q.leaves,
    q.levelRoom,?_,by rw [path];exact q.pathRoom,?_,by rw [ord];exact q.ordRoom,?_⟩
  · intro h hh;apply (q.stored h hh).transport
    intro i le hi;exact ram i (low.levels.trans ((Nat.le_add_right _ _).trans le)) (Nat.lt_of_lt_of_le hi (q.levelRoom h hh))
  · rw [path];intro i h hh
    have endCell:i.val*pathSize T+pathSize T≤k*pathSize T:=by
      calc _=(i.val+1)*pathSize T:=by rw [Nat.add_mul,Nat.one_mul]
           _≤_:=Nat.mul_le_mul_right _ i.isLt
    have sz:pathSize T=2*(T+1):=rfl
    have lo:=low.paths;have hi:=q.pathRoom
    rw [ram (a.indices 190340+i.val*pathSize T+h) (show floor≤a.indices 190340+i.val*pathSize T+h by omega) (show a.indices 190340+i.val*pathSize T+h<live by omega),
      ram (a.indices 190340+i.val*pathSize T+(T+1)+h) (show floor≤a.indices 190340+i.val*pathSize T+(T+1)+h by omega) (show a.indices 190340+i.val*pathSize T+(T+1)+h<live by omega)];exact q.paths i h hh
  · intro i hi;rw [ord];exact (ram (a.indices 190544+i) (low.ordinals.trans (Nat.le_add_right _ _)) (show a.indices 190544+i<live by have:=q.ordRoom;omega)).trans (q.ordinals i hi)
theorem restore_query_on_region {k T start live floor:ℕ}{x:Fin k→ℂ}{a orig:MachineState}(side:Bool)
    (q:QuerySource x T start live orig)(low:HierarchyFloor start floor orig)(pc:a.pc=0)
    (saved:∀u v,(u,v)∈sourceControlPairs → a.indices (permanentGeometryPort side v)=orig.indices u)
    (top:live≤a.indices 31)(ram:∀ i : ℕ, Nat.le floor i → Nat.lt i live → a.memory i=orig.memory i):
    let f:=run (persistentGeometryCopies side true) a
    execute (program (persistentGeometryCopies side true)) 9 a=some f ∧ Halted (program (persistentGeometryCopies side true)) f ∧
    QuerySource x T start live f ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i∉(persistentGeometryCopies side true).map destination → f.indices i=a.indices i:=by
  intro f;obtain ⟨ex,hf,regs,mem,re,ix⟩:=persistent_geometry_copies side true a pc
  have sz:f.indices 31=a.indices 31:=ix _ (by cases side <;>decide)
  refine ⟨ex,hf,move_query_on_region q low (sz.symm ▸ top) (fun i l h=>(congrFun mem i).trans (ram i l h)) ?_,mem,re,ix⟩
  intro i hi
  obtain ⟨v,pair⟩:∃ v,(i,v)∈sourceControlPairs:=by
    simp only [sourceGeometryPorts,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with h|h|h|h|h|h|h|h <;>subst i <;>
      first | exact ⟨193270,by decide⟩ | exact ⟨193271,by decide⟩ | exact ⟨193272,by decide⟩ | exact ⟨193273,by decide⟩
            | exact ⟨193274,by decide⟩ | exact ⟨193275,by decide⟩ | exact ⟨193276,by decide⟩ | exact ⟨193277,by decide⟩
  exact (regs i v pair).trans (saved i v pair)
end NLARootBatch.MomentGeometry
end
