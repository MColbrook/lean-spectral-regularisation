module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetOrientedPathWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGenuineSelectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry
def sourceGeometryPorts:List ℕ:=[190490,190492,190491,190425,190365,190302,190340,190544]
structure QuerySource {k:ℕ}(x:Fin k→ℂ)(T start live:ℕ)(a:MachineState):Prop where
  present:live≤a.indices 31
  dimension:a.indices 190490=k
  maxDepth:a.indices 190302=T
  stride:a.indices 190492=levelStorageWords k
  startAddr:a.indices 190491=start
  depth:a.indices 190425=Nat.clog 2 (k+1)
  leaves:a.indices 190365=2^Nat.clog 2 (k+1)
  levelRoom:∀ h,h≤T → start+h*levelStorageWords k+levelStorageWords k≤live
  stored:∀ h,h≤T → StoredSpatialLevel x h (start+h*levelStorageWords k) a.memory
  pathRoom:a.indices 190340+k*pathSize T≤live
  paths:∀ i,PathWords x T (a.indices 190340) a.memory i
  ordRoom:a.indices 190544+(k+1)≤live
  ordinals:∀ i,i≤k → a.memory (a.indices 190544+i)=(i:ℝ)
theorem QuerySource.move {k T start live:ℕ}{x:Fin k→ℂ}{a f:MachineState}(q:QuerySource x T start live a)
    (top:live≤f.indices 31)(mem:∀i,i<live → f.memory i=a.memory i)(idx:∀j,j∈sourceGeometryPorts → f.indices j=a.indices j):
    QuerySource x T start live f:=by
  have path:=idx 190340 (by decide);have ord:=idx 190544 (by decide)
  refine ⟨top,(idx _ (by decide)).trans q.dimension,(idx _ (by decide)).trans q.maxDepth,(idx _ (by decide)).trans q.stride,
    (idx _ (by decide)).trans q.startAddr,(idx _ (by decide)).trans q.depth,(idx _ (by decide)).trans q.leaves,
    q.levelRoom,?_,by rw [path];exact q.pathRoom,?_,by rw [ord];exact q.ordRoom,?_⟩
  · intro h b;exact (q.stored h b).transport (fun y _ small=>mem y (small.trans_le (q.levelRoom h b)))
  · rw [path];exact path_from_prefix x T _ live _ _ q.pathRoom mem q.paths
  · intro i b;rw [ord];exact (mem _ (by have:=q.ordRoom;omega)).trans (q.ordinals i b)
theorem true_target_path {k T start live:ℕ}{x:Fin k→ℂ}(side:Bool)(z:ℂ)(a:MachineState)(pc:a.pc=0)
    (q:QuerySource x T start live a)(node:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) (a.indices 190453)=z)(rad:‖z‖≤2):
    let pt:=if side then star z else z
    ∃ t f,execute (singleTargetPath side) t a=some f ∧ Halted (singleTargetPath side) f ∧ t≤28*(T+1)+43 ∧
      f.indices 31=a.indices 31+2*(T+1) ∧ QuerySource x T start live f ∧
      TargetScanGeometry x pt T start (a.indices 31+2*(T+1)) f ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+2*(T+1)≤y → f.memory y=a.memory y) ∧
      (∀ j,j∉axisUsed → j<193210 ∨ 193215<j → f.indices j=a.indices j) ∧
      ∀ j,j<190300 ∨ 190321<j → j∉[190300,190320,193213,190410,190411] → f.registers j=a.registers j:=by
  intro pt
  obtain ⟨t,f,op,hf,cost,ptr,top,point,words,mem,ix,re⟩:=actual_target_path side a pc z T node rad q.maxDepth
  have larger:live≤a.indices 31+2*(T+1):=by have:=q.present;omega
  have src:QuerySource x T start live f:=q.move (by rw [top];exact larger) (fun y low=>mem y (Or.inl (low.trans_le q.present))) (by
    intro j used;simp only [sourceGeometryPorts,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with h|h|h|h|h|h|h|h <;>subst j <;>exact ix _ (by decide) (by decide))
  have ctx:TargetScanGeometry x pt T start (a.indices 31+2*(T+1)) f:=
    ⟨top.ge,src.dimension,src.maxDepth,src.stride,src.startAddr,src.depth,src.leaves,fun h b=>(src.levelRoom h b).trans larger,
      src.stored,src.pathRoom.trans larger,src.paths,by rw [ptr],by rw [ptr];exact words,src.ordRoom.trans larger,src.ordinals,point⟩
  exact ⟨t,f,op,hf,cost,top,src,ctx,mem,ix,re⟩
end NLARootBatch.LocalTarget
end
