module

public import SpectralRegularisation.Implementation.RootBatchReferenceRelocatedSpatialBooksWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSaveOriginalSpatialSideWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOppositeSpatialTransportWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramSpanTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 240000
set_option maxHeartbeats 3200000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport NLARootBatch.LocalTarget
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
def bothSavedSpatialSides:=sequenceProgram (saveOriginalSpatialSide false) (saveOriginalSpatialSide true)
theorem both_saved_spatial_sides {n r l d p τ F G B:ℕ}(D:SourceData n r l)(lv:Fin n→ℕ)(R:Bool→ℕ→ℕ→ℂ)
    (a:MachineState)(pc:a.pc=0)(sw:SpatialBankWords n d τ p a)(hd:d≤n)(order:2≤n)
    (sv:SourceView n lv D.X₀ D.W₀ D.eigenvals F a)(num:NumeratorInputs D G a)(prefixF:F≤B)(prefixG:G≤B)
    (radii:∀side i,‖sortedLowPole D lv side d i‖≤2)(banks:∀side,IntegerGramBank n d p (R side) (a.indices (mantissaPort side)) a)
    (edge:∀side,a.indices (mantissaPort side)+2*((n-d)*(n-d))≤B)
    (right:a.indices 190520=B)(left:a.indices 190523=B+directoryWordCount (τ+14) (n-d))
    (top:B+2*directoryWordCount (τ+14) (n-d)≤a.indices 31)(size:a.indices 190522=n-d):
    let k:=n-d
    let T:=τ+14
    let cost:=fun side=>staticSideBudget n k T (momentPackingBits n p) (∑i∈Finset.range k,rowPriceAt D side lv (d+i))+10
    let extra:=fun side=>staticCacheAdded k (numeratorWidth side r l) T+queryAdded k (numeratorWidth side r l) T
    let C:=directoryWordCount T k
    ∃t f,execute bothSavedSpatialSides t a=some f ∧ Halted bothSavedSpatialSides f ∧ t≤cost false+1+cost true ∧
      (∀side:Bool,ResidentSpatialSide side (sortedLowPole D lv side d) p T (B+2*C) (B+(if side then C else 0)) (R side) f) ∧
      SourceView n lv D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧ SpatialBankWords n d τ p f ∧
      (∀i∈staticCarry,i<194000 → f.indices i=a.indices i) ∧ (∀i∈staticCarry,f.registers i=a.registers i) ∧
      a.indices 31≤f.indices 31 ∧ (∀i,i<B → f.memory i=a.memory i) ∧ f.indices 31≤a.indices 31+extra false+extra true:=by
  intro k T cost extra C
  have ba:B≤a.indices 31:=(Nat.le_add_right _ _).trans top
  have rdir:a.indices (gramDirectoryPort false)=B:=right
  have ldir:a.indices (gramDirectoryPort true)=B+C:=left
  have rend:slotEnd (a.indices (gramDirectoryPort false)) (T+1) k=B+C:=by rw [rdir];rfl
  obtain ⟨u,g,run,hg,billR,resR,sg,ng,wg,keepR,reR,growR,oldR,capR⟩:=
    save_original_spatial_side D lv false (R false) a pc sw hd order sv num (rdir.symm ▸ prefixF) (rdir.symm ▸ prefixG)
      (radii false) (banks false) (rdir.symm ▸ edge false) (show slotEnd _ _ _≤B+2*C by rw [rend];omega) top size
  let g0:MachineState:={g with pc:=0}
  have sameR(i:ℕ)(hi:i∈staticCarry)(lo:i<194000):g0.indices i=a.indices i:=keepR i hi (save_below_geometry false lo)
  have ws:SpatialBankWords n d τ p g0:=⟨wg.dimension,wg.cutoff,wg.requested,wg.threshold,wg.depth,wg.terms,wg.width,wg.bits,wg.mesh,wg.shift,wg.radix⟩
  have vs:SourceView n lv D.X₀ D.W₀ D.eigenvals F g0:=sg.transport sg.live (fun _ _=>rfl) (fun _ _=>rfl)
  have ns:NumeratorInputs D G g0:=ng.transport (fun _ _=>rfl) (fun _ _=>rfl)
  have ptr:g0.indices (mantissaPort true)=a.indices (mantissaPort true):=sameR _ (by decide) (by decide)
  have gl:g0.indices (gramDirectoryPort true)=B+C:=(sameR _ (by decide) (by decide)).trans ldir
  have endL:slotEnd (g0.indices (gramDirectoryPort true)) (T+1) k=B+2*C:=by rw [gl];change B+C+C=B+2*C;omega
  have beforeR:∀i,i<B → g0.memory i=a.memory i:=fun i h=>oldR i (h.trans_le ba) (Or.inl (rdir.symm ▸ h))
  have bl:IntegerGramBank n d p (R true) (g0.indices (mantissaPort true)) g0:=by
    rw [ptr];apply IntegerGramBank.on_span (f:=g0) (banks true) ((banks true).span.trans growR);intro i _ h;exact beforeR i (h.trans_le (edge true))
  obtain ⟨v,f,next,hf,billL,resL,sf,nf,wf,keepL,reL,growL,oldL,capL⟩:=
    save_original_spatial_side D lv true (R true) g0 rfl ws hd order vs ns (gl.symm ▸ prefixF.trans (Nat.le_add_right _ _))
      (gl.symm ▸ prefixG.trans (Nat.le_add_right _ _)) (radii true) bl
      (by rw [ptr,gl];exact (edge true).trans (Nat.le_add_right _ _)) endL.le (top.trans growR)
      ((sameR _ (by decide) (by decide)).trans size)
  let out:=relocateState (saveOriginalSpatialSide false).length f
  have gr:g.indices 31≤out.indices 31:=growL
  have rr:ResidentSpatialSide false (sortedLowPole D lv false d) p T (B+2*C) B (R false) g:=rdir ▸ resR
  have rr':ResidentSpatialSide false (sortedLowPole D lv false d) p T (B+2*C) B (R false) out:=by
    apply rr.transport gr
    · intro i _ h
      have hB:i<B+C:=h
      exact oldL i (hB.trans_le ((show B+C≤B+2*C by omega).trans (show B+2*C≤g0.indices 31 from top.trans growR))) (Or.inl (gl.symm ▸ hB))
    · intro i h hi;exact oldL i hi (Or.inr (endL.symm ▸ h))
    · intro u v hit;obtain ⟨part,other⟩:=opposite_saved_key hit;exact keepL _ part other
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ run hg next,halted_sequence _ _ _ hf,
    Nat.add_le_add (Nat.add_le_add_right billR 1) billL,?_,sf.transport sf.live (fun _ _=>rfl) (fun _ _=>rfl),
    nf.transport (fun _ _=>rfl) (fun _ _=>rfl),⟨wf.dimension,wf.cutoff,wf.requested,wf.threshold,wf.depth,wf.terms,wf.width,wf.bits,wf.mesh,wf.shift,wf.radix⟩,
    fun i hi lo=>(keepL i hi (save_below_geometry true lo)).trans (sameR i hi lo),fun i hi=>(reL i hi).trans (reR i hi),
    growR.trans gr,?_,?_⟩
  · intro o;cases o
    · simpa only [Bool.false_eq_true,if_false,Nat.add_zero] using rr'
    · have h:ResidentSpatialSide true (sortedLowPole D lv true d) p T (B+2*C) (B+C) (R true) f:=gl ▸ resL
      exact h.relocate (saveOriginalSpatialSide false).length
  · intro i hi;exact (oldL i (hi.trans_le (ba.trans growR)) (Or.inl (gl.symm ▸ hi.trans_le (Nat.le_add_right _ _)))).trans (beforeR i hi)
  · have gBound:g.indices 31≤a.indices 31+extra false:=by simpa only [extra,k,T,Nat.add_assoc] using capR
    have fBound:f.indices 31≤g.indices 31+extra true:=by simpa only [g0,extra,k,T,Nat.add_assoc] using capL
    exact fBound.trans (Nat.add_le_add_right gBound _)
end NLARootBatch.MomentGeometry
end
