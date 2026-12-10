module

public import SpectralRegularisation.Implementation.RootBatchMeasuredWordsToSelectedScenesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceExecutedCofactorBookWork
public import SpectralRegularisation.Implementation.RootBatchMarkedTargetNodeGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Gather
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferenceTransport NLARootBatch.ReferenceStarter
  NLARootBatch.FinalQ NLARootGeneralCandidate NLAResolventVectorAccuracy NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator
theorem SelectedPanelStartup.routed {n r l m:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z} {ids:Fin m→Fin n}
    {out a f:MachineState} (scene:SelectedPanelStartup D z pick ids a f)
    (span:out.indices 31≤a.indices 31) (old:∀ w,w<out.indices 31 → a.memory w=out.memory w)
    (ports:∀ k,k∈[183040,183041,180012] → a.indices k=out.indices k) : RoutedSourcePanels (r:=r) (l:=l) z ids out f:=by
  refine ⟨scene.dim,fun w hw=>(scene.old w (hw.trans_le span)).trans (old w hw),span.trans scene.src,scene.safe,scene.room,scene.queries,scene.node,?_,?_,?_⟩
  · intro side;cases side
    · exact (scene.dir false).trans (ports _ (by decide))
    · exact (scene.dir true).trans (ports _ (by decide))
  · intro side;exact (scene.count side).trans (ports _ (by decide))
  · intro side;cases side <;> exact scene.cap _
def measuredSelectedReconstruction:=sequenceProgram measuredSelectedScenes bothSelectedScans
theorem measured_to_reconstructed_directions {p:Parameters} {A base:CMatrix p.n} {k r l G width:ℕ}
    {orig ready selected out a:MachineState} (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig) (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig)
    (groups:ReachedGroupSources (p:=p) D G ready out) (ends:∀ side,tailAddress side out+21≤out.indices 183049)
    (z:Fin p.n→ℂ) (pick:Selected D z) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (inj:Function.Injective z)
    (H:D.H≤(2:ℝ)^targetEnvelope p.n p.L) (mat:‖D.B‖≤3/2)
    (pc:a.pc=0) (lev:a.indices 91010=p.L) (source:RealMomentSource D z pick width a) (raw:AbsoluteAdjugateSources D z pick a)
    (span:out.indices 31≤a.indices 31) (old:∀ w,w<out.indices 31 → a.memory w=out.memory w)
    (ports:∀ t,t∈[183040,183041,180012] → a.indices t=out.indices t):
    let m:=a.indices 107700
    let M:=(2:ℝ)^20*(p.n:ℝ)/a.registers 106180
    ∃ t f score,execute countedWithTargetNorms t a=some f ∧ Halted countedWithTargetNorms f ∧ TargetCountWords D z pick width a f score ∧
      (f.indices 107700≤f.indices 114013 → ∃ (T:ℕ) (g:MachineState) (ids:Fin m→Fin p.n) (P:Bool→Fin m→ℝ) (F:ℕ),
        execute measuredSelectedReconstruction T a=some g ∧ Halted measuredSelectedReconstruction g ∧
        T≤2000*(p.n+1)*(width+1)^2+32*p.n+5017*(p.n+1)*(Nat.clog 2 (p.n+1)+1)+57*m+
          m*(11600*p.L+95*(r+l))+150+
          m*(selectedRowPrice p.n p.L (finalBits p.n) l F+2)+m*(selectedRowPrice p.n p.L (finalBits p.n) r F+2)+8 ∧
        Function.Injective ids ∧ (∀ j,4*M<score (ids j)) ∧
        (∀ i:Fin m,‖panelVector p.n g false i-(((P false i)⁻¹:ℝ):ℂ) • plainColumn (sourceRight D (z (ids i)) (pick.rc (ids i)))‖≤1/(10000*(p.n:ℝ)^4)) ∧
        (∀ i:Fin m,‖panelVector p.n g true i-(((P true i)⁻¹:ℝ):ℂ) • rowVec (sourceLeft D (z (ids i)) (pick.lr (ids i)))‖≤1/(10000*(p.n:ℝ)^4)) ∧
        ∀ w,w<out.indices 31 → g.memory w=out.memory w):=by
  intro m M
  obtain ⟨t,f,score,go,hf,data,high⟩:=measured_words_to_selected_scenes near inj H a pc lev source raw
  refine ⟨t,f,score,go,hf,data,?_⟩
  intro enough
  obtain ⟨u,b,ids,first,st,cost,scene,distinct,marked⟩:=high enough
  let c:={b with pc:=0}
  have carried:SelectedPanelStartup D z pick ids a c:=⟨scene.book.transport rfl rfl (fun _ _=>rfl),scene.dim,scene.old,scene.src,scene.safe,scene.room,scene.queries,
    scene.node,scene.dir,scene.count,scene.cap,scene.leftOffset,scene.rightOffset,scene.leftPanel,scene.rightPanel,scene.ordinal,scene.one,scene.source,scene.order,scene.before⟩
  obtain ⟨rad,nz⟩:=matched_selected_node_geometry D z near mat
  obtain ⟨v,h,second,sh,tariff,right,left,_,frame⟩:=execute_selected_cofactor_panels obs flag D values X W groups ends z pick ids carried.book
    (SelectedPanelStartup.routed carried span old ports) (fun i=>rad (ids i)) (fun i=>nz (ids i)) rfl carried.ordinal carried.one carried.source carried.order
  refine ⟨_,relocateState measuredSelectedScenes.length h,ids,(fun side i=>storedTargetScale c side i),c.indices 177027,
    execute_sequence _ _ _ _ _ _ _ first st second,halted_sequence _ _ _ sh,?_,distinct,marked,right,left,?_⟩
  · change u+1+v≤_
    change v≤m*(selectedRowPrice p.n p.L (finalBits p.n) l (c.indices 177027)+2)+
      m*(selectedRowPrice p.n p.L (finalBits p.n) r (c.indices 177027)+2)+7 at tariff
    dsimp only [m] at *
    omega
  · intro w hw;exact (frame w (hw.trans_le (span.trans carried.src))).trans ((carried.old w (hw.trans_le span)).trans (old w hw))
end NLARootBatch.Gather
end
