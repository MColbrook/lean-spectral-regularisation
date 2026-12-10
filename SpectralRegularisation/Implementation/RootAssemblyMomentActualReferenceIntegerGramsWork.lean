module

public import SpectralRegularisation.Implementation.RootAssemblyOriginalMomentCachedBanksWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentActualReferenceGramInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIntegerGramSourceFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentTrueReferenceGramMagnitudeWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentObservedGramDepthsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentObservedGramSourceFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
  NLARootRecurrentSelector NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence NLARootMixedQR
  NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups NLAResolventTrueVectors NLARootBatch.GroupDriver
  NLARootBatch.FinalQ NLARootBatch.MomentGeometry
open scoped Matrix.Norms.L2Operator InnerProduct


def referenceIntegerGrams:=sequenceProgram referenceBothGramProgram quantizeBothGrams

theorem actual_reference_integer_grams {p:Parameters} {A base:CMatrix p.n} {j v r l G:ℕ} {s ready selected:MachineState}
    (obs:RoundObservation p A base j s ready selected) (controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected) (done:Halted secondSelector selected)
    (flag:selected.indices 114016=2) (D:SourceData p.n r l)
    (mx:D.X₀=physicalX p.n s) (mw:D.W₀=physicalW p.n s) (mp:D.eigenvals=physicalValues p.n s)
    (num:NumeratorInputs D G s) (words:G≤s.indices 31):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let level:=orderedLevel levels
    let τ:=spatialCutoff p.n
    let d:=highCount level τ
    let prec:=momentPrecision τ p.n
    let x:=fun side i=>observedSource side (physicalX p.n s) (physicalW p.n s) (sortedPermutation levels i)
    ∃(t:ℕ)(f:MachineState)(Q R U V:CMatrix p.n),
      execute referenceIntegerGrams t {selected with pc:=0}=some f ∧ Halted referenceIntegerGrams f ∧
      t≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L r+sideCost p.n p.L l+
        observedGramClock p.n (groupCount level) d τ+21+integerBankClock p.n d prec ∧
      QRPrefix le_rfl (x false) (fun i=>2^level i) Q R ∧ QRPrefix le_rfl (x true) (fun i=>2^level i) U V ∧
      (∀ side,IntegerGramBank p.n d prec (extendR (if side then V else R)) (f.indices (mantissaPort side)) f) ∧
      f.indices 187462=p.n-d ∧ f.indices 187463=momentPackingBits p.n prec ∧
      f.registers 187464=groupMesh (momentPackingBits p.n prec) ∧
      f.registers 187465=(groupMantissa (momentPackingBits p.n prec):ℝ) ∧
      f.registers 187466=((2^(26*momentPackingBits p.n prec):ℕ):ℝ) ∧
      f.indices 180000=p.n ∧ f.indices 185150=d ∧
      (∀ i:Fin p.n,i.val<d ↔ τ<2^(level i)) ∧ d*τ≤322*p.n*p.L ∧ d≤p.n ∧
      SourceView p.n levels D.X₀ D.W₀ D.eigenvals (f.indices 180013) f ∧ NumeratorInputs D G f ∧ G≤f.indices 31 ∧
      (∀ y,y<G → f.memory y=s.memory y):=by
  intro levels level τ d prec x
  obtain ⟨u,w,a,f,Q,R,U,V,_,_,_,_,full,hFull,price,qr,ul,grams,N,Dcnt,P,_,_,_,exactCut,spent,ok,src,num,live,_,oldRoot,_⟩:=
    actual_reference_gram_inputs obs controls scan done flag D mx mw mp num words
  let h:MachineState:={relocateState actualBatchGroupSources.length f with pc:=0}
  let B:=fun side:Bool=>extendR (if side then V else R)
  have gm(side:Bool):MeasuredTailGram p.n d prec (B side) (h.indices (gramResultPort side)) h:=
    (grams side).2.copy le_rfl (fun _ _=>rfl)
  have bound:∀ side,∀ i j:Fin (p.n-d),‖((tailMatrix d p.n (B side))ᴴ*tailMatrix d p.n (B side)) i j‖≤16:=by
    intro side;cases side
    · exact observed_true_gram_bounds obs flag false Q R d qr
    · exact observed_true_gram_bounds obs flag true U V d ul
  obtain ⟨v,g,run,hg,clock,ib,compact,bits,mesh,shift,radix,top,mem,cut,order,ptrs,backup⟩:=
    both_measured_integer_banks h rfl p.n d prec B N Dcnt P (by have:=p.order;omega) gm bound
  let out:=relocateState referenceBothGramProgram.length g
  have grown:h.indices 31≤g.indices 31:=by rw [top];omega
  have source:SourceView p.n levels D.X₀ D.W₀ D.eigenvals (h.indices 180013) h:=
    src.transport src.live (fun _ _=>rfl) (fun _ _=>rfl)
  have input:NumeratorInputs D G h:=num.transport (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨vFinal,nFinal⟩:=view_after_integer_grams run grown mem source input live
  have dir:out.indices 180013=h.indices 180013:=integer_gram_source_frame run _ (by decide)
  refine ⟨_,out,Q,R,U,V,execute_sequence _ _ _ _ _ _ _ full hFull run,halted_sequence _ _ _ hg,?_,qr,ul,?_,
    compact,bits,mesh,shift,radix,order,cut,exactCut,spent,ok,?_,nFinal.transport (fun _ _=>rfl) (fun _ _=>rfl),live.trans grown,?_⟩
  · change u+1+w+1+v≤_; change u+1+w≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L r+sideCost p.n p.L l+observedGramClock p.n (groupCount level) d τ+20 at price;change v≤ integerBankClock p.n d prec at clock;omega
  · intro side;exact (ib side).copy le_rfl (fun _ _=>rfl)
  · rw [dir];exact vFinal.transport vFinal.live (fun _ _=>rfl) (fun _ _=>rfl)
  · intro y hy;exact (mem y (hy.trans_le live)).trans (oldRoot y (hy.trans_le words))
end NLARootBatch.MomentConstruction
end
