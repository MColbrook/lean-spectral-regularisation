module

public import SpectralRegularisation.Implementation.RootBatchRankPreparedSceneExactHeapWork
public import SpectralRegularisation.Implementation.RootBatchRankGuardedPanelHeapWork
public import SpectralRegularisation.Implementation.RootBatchActuallyMeasuredSignInputsWork
public import SpectralRegularisation.Implementation.RootBatchSelectedScenesAfterSharedMeasurementWork
public import SpectralRegularisation.Implementation.RootBatchPostCountOriginalSceneFrameWork
public import SpectralRegularisation.Implementation.RootBatchSharedPhysicalRankMeasurementWork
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
theorem priced_post_count_sign_inputs {p:Parameters} {A base:CMatrix p.n} {k r l G width:ℕ}
    {orig ready selected out a f:MachineState} (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig) (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig)
    (groups:ReachedGroupSources (p:=p) D G ready out) (ends:∀ side,tailAddress side out+21≤out.indices 183049)
    (z:Fin p.n→ℂ) (pick:Selected D z) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))     (H:D.H≤(2:ℝ)^targetEnvelope p.n p.L) (mat:‖D.B‖≤3/2)
    (lev:a.indices 91010=p.L) (source:RealMomentSource D z pick width a) (raw:AbsoluteAdjugateSources D z pick a)
    (span:out.indices 31≤a.indices 31) (old:∀ w,w<out.indices 31 → a.memory w=out.memory w)
    (ports:∀ t,t∈[183040,183041,180012] → a.indices t=out.indices t)
    (score:Fin p.n→ℝ)(data:TargetCountWords D z pick width a f score)(enough:f.indices 107700≤f.indices 114013)
    (headers:∀i∈NLARootBatch.Log.Correction.iterationMeasurePorts,f.indices i=a.indices i ∧ f.registers i=a.registers i):
    let m:=a.indices 107700
    let M:=(2:ℝ)^20*(p.n:ℝ)/a.registers 106180
∃ (T:ℕ) (g:MachineState) (ids:Fin m→Fin p.n) (rows:Bool→ℕ→PaperRow p.n),
        execute (guardOriginal postCountScenes) T {f with pc:=0}=some g ∧ Halted (guardOriginal postCountScenes) g ∧
        g.indices 177027=measuredPanelTop (f.indices 31) p.n m r l ∧
        T≤17*p.n+57*m+
          m*(11600*p.L+95*(r+l))+339 ∧
        Function.Injective ids ∧ (∀ j,4*M<score (ids j)) ∧
        SelectedPanelStartup D z pick ids a {g with pc:=0} ∧ OriginalPortFrame a {g with pc:=0} ∧
        MeasuredSignInputs D z pick ids p.L rows {g with pc:=0}:=by
  intro m scoreCut
  obtain ⟨u,b,ids,first,st,firstFront,cost,scene,distinct,marked⟩ := selected_scene_frontier near H a f score lev source raw data enough (fun i hi=>(headers i (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide)).1)
    (fun i hi=>(headers i (by simp [NLARootBatch.Log.Correction.iterationMeasurePorts,hi])).1)
  obtain ⟨g,eg,hg,save,frame,_,keptFront⟩:=protect_scene_and_top_for_original_input rfl first st scene
  let c:={g with pc:=0}
  have carry:SelectedPanelStartup D z pick ids a c:=save.transport_final rfl (fun _ _=>rfl)
  obtain ⟨rad,nz⟩:=matched_selected_node_geometry D z near mat
  obtain ⟨rows,panels,rowsOK,price⟩:=priced_panels_of_stored_cofactors obs flag D values X W groups ends z pick ids carry.book
    (SelectedPanelStartup.routed carry span old ports) (fun i=>rad (ids i)) (fun i=>nz (ids i))
  have initial(k:ℕ)(h:k∈originalStepPorts):f.indices k=a.indices k ∧ f.registers k=a.registers k:=headers k (by simp [NLARootBatch.Log.Correction.iterationMeasurePorts,h])
  have oldFrame:OriginalPortFrame a c:=⟨fun i hi=>(frame.src i hi).trans (initial i (by simp [originalStepPorts,hi])).1,
    fun i hi=>(frame.pencil i hi).trans (initial i (by simp [originalStepPorts,hi])).1,
    fun i hi=>(frame.realWord i hi).trans (initial i (by simp [originalStepPorts,hi])).2⟩
  refine ⟨_,g,ids,rows,eg,hg,keptFront.trans firstFront,by dsimp only [m];omega, distinct,marked,carry,oldFrame,⟨panels,rowsOK,?_,?_,?_,price⟩⟩
  · exact fun side i=>(carry.book.scale side i).2.1
  · intro i;simpa only [trueRows,row_norm,storedTargetScale,actualTargetNorm,c,ite_true,ite_false,Bool.false_eq_true] using (carry.book.scale true i).2.2.2
  · intro i;simpa only [trueCols,col_norm,storedTargetScale,actualTargetNorm,c,ite_true,ite_false,Bool.false_eq_true] using (carry.book.scale false i).2.2.2
end NLARootBatch.Gather
end
