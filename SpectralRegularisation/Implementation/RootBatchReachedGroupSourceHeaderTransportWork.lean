module

public import SpectralRegularisation.Implementation.RootBatchGroupsForCertifiedRootChoiceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
  NLAIndividualReferenceSelector NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups
  NLARootBatch.GroupDriver NLARootBatch.FinalQ NLAResolventTrueVectors
def readGroupPorts:List ℕ:=[31,114003,114352,120002,120003,120004,178100,180012,180013,181210,181211,181212,181213,183040,183041,183049]
theorem ReachedGroupSources.after_guard {p:Parameters}{r l F:ℕ}{D:SourceData p.n r l}{ready a b:MachineState}
    (h:ReachedGroupSources (p:=p) D F ready a)(mem:b.memory=a.memory)
    (ports:∀i∈readGroupPorts,b.indices i=a.indices i):ReachedGroupSources (p:=p) D F ready b:=by
  have front:=ports 31 (by decide)
  have last:=ports 183049 (by decide)
  have dir:=ports 180013 (by decide)
  have count:=ports 180012 (by decide)
  have ar(side:Bool):b.indices (descriptorArenaPort side)=a.indices (descriptorArenaPort side):=by
    cases side <;> apply ports <;> decide
  have endQ(side:Bool):tailAddress side b=tailAddress side a:=by
    unfold tailAddress; cases side <;> simp [descriptorArenaPort,ports 183041 (by decide),ports 183040 (by decide),count]
  obtain ⟨Q,R,U,V,qs,raw,okR,okL,rows,tail,basis,zero,dims,n,src,num,split,tbl,cap⟩:=h
  refine ⟨Q,R,U,V,qs,raw,okR,okL,?_,?_,basis,zero,count.trans dims,(ports _ (by decide)).trans n,?_,?_,?_,?_,?_⟩
  · intro side g;rw [mem,ar,last,front];exact rows side g
  · intro side;rw [mem,endQ,last];exact tail side
  · rw [dir]
    apply src.transport (by rw [front];exact src.live) (fun _ _=>congrFun mem _)
    intro i hi;apply ports;simp only [readGroupPorts,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega
  · apply num.transport (fun _ _=>congrFun mem _)
    intro i hi;apply ports;simp only [readGroupPorts,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega
  · rw [ports 183041 (by decide),ports 183040 (by decide),count];exact split
  · rw [dir,ports 183040 (by decide)];exact tbl
  · rw [last,front];exact cap
end NLARootBatch.ReferenceStarter
end
