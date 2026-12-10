module

public import SpectralRegularisation.Implementation.RootBatchPhysicalStagedGroupRefreshWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed
theorem OriginalReadableThin.of_same_reference {n r l slot start rows b floor front:ℕ}{D E:SourceData n r l}{side:Bool}
    {lv:Fin n→ℕ}{mem:ℕ→ℝ}(h:OriginalReadableThin side D lv slot start rows b floor front mem)
    (w:E.W₀=D.W₀)(q:E.Q=D.Q)(s:E.S=D.S)(p:E.eigenvals=D.eigenvals):
    OriginalReadableThin side E lv slot start rows b floor front mem:=by
  have eqv(i:Fin n)(j:ℕ):scaledNumeratorEntry side E i j=scaledNumeratorEntry side D i j:=by
    simp only [scaledNumeratorEntry,rawNumeratorEntry,w,s,q]
  have pole(i:Fin n):sourcePole side E i=sourcePole side D i:=by simp only [sourcePole,p]
  obtain ⟨matrix,poles,qr,U,src,pack,stored,low,ord,top,sz,width,original,loc,ports,rec,words,factor⟩:=h
  refine ⟨matrix,poles,qr,U,src,pack,stored,low,ord,top,sz,width,?_,loc,ports,rec,words,?_⟩
  · intro u hu i wherei t ht;rw [eqv];exact original u hu i wherei t ht
  · refine ⟨⟨?_,?_⟩,factor.size,factor.rank,factor.width,factor.source_ptr,factor.pole_ptr,factor.small,
      factor.left_span,factor.thin_span,factor.exceptional_span,factor.pole_span,factor.basis,factor.factors,factor.planes,
      factor.tables_live,factor.conditioned⟩
    · intro u hu i wherei j hj;rw [eqv];exact factor.raw.words u hu i wherei j hj
    · intro u hu i wherei;rw [pole];exact factor.raw.nodes u hu i wherei
end NLARootBatch.ReferenceTransport
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferenceTransport NLARootLocalStagePotential
theorem ReachedGroupSources.of_same_reference {p:Parameters}{r l G:ℕ}{D E:SourceData p.n r l}{ready out:MachineState}
    (groups:ReachedGroupSources (p:=p) D G ready out)(x:E.X₀=D.X₀)(w:E.W₀=D.W₀)(q:E.Q=D.Q)(s:E.S=D.S)(v:E.eigenvals=D.eigenvals):
    ReachedGroupSources (p:=p) E G ready out:=by
  obtain ⟨Q,R,U,V,cs,raw,right,left,pack,tails,basis,padding,count,dim,src,num,split,table,live⟩:=groups
  refine ⟨Q,R,U,V,cs,raw,?_,?_,fun side g=>⟨(pack side g).1,(pack side g).2.of_same_reference w q s v⟩,
    tails,basis,padding,count,dim,?_,⟨num.right_rank,num.left_rank,num.right_span,num.left_span,num.q.trans q.symm,num.left.trans s.symm⟩,split,table,live⟩
  · simpa only [x,w] using right
  · simpa only [x,w] using left
  · simpa only [x,w,v] using src
end NLARootBatch.ReferenceStarter
end
