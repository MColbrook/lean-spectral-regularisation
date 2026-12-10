module

public import SpectralRegularisation.Implementation.RootBatchReferencePricedCofactorPanelsWork
public import SpectralRegularisation.Implementation.RootBatchProtectedMeasuredSceneWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredSelectedRowReconstructionWork
public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalPanelsThroughPencilRelativeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace NLARootBatch.Gather
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferenceTransport NLARootBatch.ReferenceStarter
  NLARootBatch.FinalQ NLARootGeneralCandidate NLAResolventVectorAccuracy NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator
structure MeasuredSignInputs {n r l m:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z) (ids:Fin m→Fin n)
    (pL:ℕ) (rows:Bool→ℕ→PaperRow n) (a:MachineState):Prop where
  panel:∀ side,FrozenSelectedPanel a side (rows side) m
  actual:∀ i:Fin m, Nonempty (RightSourceRow (rows false i.val) D (z (ids i)) (pick.rc (ids i)) (storedTargetScale a false i)) ∧
    Nonempty (LeftSourceRow (rows true i.val) D (z (ids i)) (pick.lr (ids i)) (storedTargetScale a true i))
  positive:∀ side,∀ i:Fin m,0<storedTargetScale a side i
  leftBound:∀ i:Fin m,storedTargetScale a true i≤4*‖trueRows D z pick ids i‖
  rightBound:∀ i:Fin m,storedTargetScale a false i≤4*‖trueCols D z pick ids i‖
  price:∀ side,rowCostPrefix (rows side) (numeratorWidth side r l) m≤m*(selectedRowPrice n pL (finalBits n) (numeratorWidth side r l) (a.indices 177027)+2)
theorem measured_sign_inputs {p:Parameters} {A base:CMatrix p.n} {k r l G width:ℕ}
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
      (f.indices 107700≤f.indices 114013 → ∃ (T:ℕ) (g:MachineState) (ids:Fin m→Fin p.n) (rows:Bool→ℕ→PaperRow p.n),
        execute (guardOriginal measuredSelectedScenes) T a=some g ∧ Halted (guardOriginal measuredSelectedScenes) g ∧
        T≤2000*(p.n+1)*(width+1)^2+32*p.n+5017*(p.n+1)*(Nat.clog 2 (p.n+1)+1)+57*m+
          m*(11600*p.L+95*(r+l))+339 ∧
        Function.Injective ids ∧ (∀ j,4*M<score (ids j)) ∧
        SelectedPanelStartup D z pick ids a {g with pc:=0} ∧ OriginalPortFrame a {g with pc:=0} ∧
        MeasuredSignInputs D z pick ids p.L rows {g with pc:=0}):=by
  intro m scoreCut
  obtain ⟨t,f,score,go,hf,data,high⟩:=measured_words_to_selected_scenes near inj H a pc lev source raw
  refine ⟨t,f,score,go,hf,data,?_⟩
  intro enough
  obtain ⟨u,b,ids,first,st,cost,scene,distinct,marked⟩:=high enough
  obtain ⟨g,eg,hg,save,frame,_⟩:=protect_measured_scene pc first st scene
  let c:={g with pc:=0}
  have carry:SelectedPanelStartup D z pick ids a c:=save.transport_final rfl (fun _ _=>rfl)
  obtain ⟨rad,nz⟩:=matched_selected_node_geometry D z near mat
  obtain ⟨rows,panels,rowsOK,price⟩:=priced_panels_of_stored_cofactors obs flag D values X W groups ends z pick ids carry.book
    (SelectedPanelStartup.routed carry span old ports) (fun i=>rad (ids i)) (fun i=>nz (ids i))
  refine ⟨_,g,ids,rows,eg,hg,by dsimp only [m];omega, distinct,marked,carry,⟨frame.src,frame.pencil,frame.realWord⟩,⟨panels,rowsOK,?_,?_,?_,price⟩⟩
  · exact fun side i=>(carry.book.scale side i).2.1
  · intro i;simpa only [trueRows,row_norm,storedTargetScale,actualTargetNorm,c,ite_true,ite_false,Bool.false_eq_true] using (carry.book.scale true i).2.2.2
  · intro i;simpa only [trueCols,col_norm,storedTargetScale,actualTargetNorm,c,ite_true,ite_false,Bool.false_eq_true] using (carry.book.scale false i).2.2.2
end NLARootBatch.Gather
end
