module

public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialBooksAcrossRefreshWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRawSpatialWordsWork
public import SpectralRegularisation.Implementation.RootBatchHeadReferenceMemoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 220000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.LocalTarget NLARootBatch.ExactHead
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.ReferenceTransport NLANaturalIndexCode NLARootBatch.FinalQ NLARootBatch.TriangularPreparation NLARootMixedQR
theorem reopen_for_measured_source {n d prec τ r l floor F G:ℕ}{D:SourceData n r l}{z:Fin n→ℂ}{pick:Selected D z}
    (side:Bool)(lv:Fin n→ℕ)(R:Bool→CMatrix n)(a:MachineState)(pc:a.pc=0)
    (head:HeadMemory D z pick lv R d F G a)(words:SpatialBankWords n d τ prec a)
    (resident:ResidentSpatialSide side (sortedLowPole D lv side d) prec (τ+14) floor (a.indices (gramDirectoryPort side)) (extendR (R side)) a)
    (bank:IntegerGramBank n d prec (extendR (R side)) (a.indices (mantissaPort side)) a):
    let f:=run (persistentGeometryCopies side true) a
    execute (program (persistentGeometryCopies side true)) 9 a=some f ∧ Halted (program (persistentGeometryCopies side true)) f ∧
      HeadMemory D z pick lv R d F G f ∧ SpatialBankWords n d τ prec f ∧
      StoredAtlasWindows prec (τ+14) floor (f.indices (gramDirectoryPort side)) (f.indices 31) (sortedLowPole D lv side d) (extendR (R side)) f.memory ∧
      (∃ start live,QuerySource (sortedLowPole D lv side d) (τ+14) start live f) ∧
      IntegerGramBank n d prec (extendR (R side)) (f.indices (mantissaPort side)) f ∧
      f.indices 31=a.indices 31 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀i,i∉(persistentGeometryCopies side true).map destination → f.indices i=a.indices i:=by
  intro f;obtain ⟨start,live,saved⟩:=resident.query
  obtain ⟨go,hf,q,mem,re,ix⟩:=saved.open pc
  have top:f.indices 31=a.indices 31:=ix _ (by cases side <;>decide)
  have old:∀i,i<a.indices 31 → f.memory i=a.memory i:=fun i _=>congrFun mem i
  have h:HeadMemory D z pick lv R d F G f:=head.move top.ge old (by
    intro i hi;have safe:∀v∈sharedHeadPorts,v∉(persistentGeometryCopies side true).map destination:=by cases side <;>decide +kernel
    exact ix _ (safe i hi))
  have ws:SpatialBankWords n d τ prec f:=
    ⟨h.dim,h.cut,(ix _ (by cases side <;>decide)).trans words.requested,(ix _ (by cases side <;>decide)).trans words.threshold,
      q.maxDepth,(ix _ (by cases side <;>decide)).trans words.terms,(ix _ (by cases side <;>decide)).trans words.width,
      (ix _ (by cases side <;>decide)).trans words.bits,(congrFun re _).trans words.mesh,(congrFun re _).trans words.shift,(congrFun re _).trans words.radix⟩
  have dir:f.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side):=ix _ (by cases side <;>decide)
  have dig:f.indices (mantissaPort side)=a.indices (mantissaPort side):=ix _ (by cases side <;>decide)
  refine ⟨go,hf,h,ws,?_,⟨start,live,q⟩,?_,top,mem,re,ix⟩
  · rw [dir,top,mem];exact resident.windows
  · rw [dig];exact bank.copy top.ge old
end NLARootBatch.MomentGeometry
end
