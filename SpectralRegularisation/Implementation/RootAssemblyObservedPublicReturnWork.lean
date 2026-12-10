module

public import SpectralRegularisation.Implementation.RootAssemblyObservedMeasuredReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentBasisPreparationWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralAllComputedFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace NLARootIndividualReference
open NLARootAssemblyChildReceiver Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn
  NLARootAssemblyPublicError NLAMatrixMemoryRefinement NLARootAssemblyShiftWrite NLARootLiteralFirstSelection NLARootAssemblyFirstStop
  NLABalancedRecoveryStageSequence NLARootAssemblyBasisWrite NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootAssemblyGridOrigin NLARootRecurrentSelector
open scoped Matrix.Norms.L2Operator
def correctedPrepared (pre child:Program):=sequenceProgram (sequenceProgram pre (correctedShiftReturn child)) correctedBasisPreparation
def correctedPublication (pre child:Program):=
  publishAll (sequenceProgram (correctedPrepared pre child) (sequenceProgram (instructions 0 0 (protectShift gatherAndStore)) finishParentMatrix))

theorem output_fields_equal {n:ℕ} (x y:Output n) (a:x.perturbation=y.perturbation) (b:x.eigenvalues=y.eigenvalues)
    (c:x.eigenbasis=y.eigenbasis) (d:x.inverseEigenbasis=y.inverseEigenbasis):x=y:=by
  cases x;cases y;simp only at a b c d;cases a;cases b;cases c;cases d;rfl

/-- All four publicly decoded fields, reached from the given original-input
prefix followed by the corrected rescan's positive retained return. The
quantitative estimates refer to the same child response and separation shift. -/
theorem publish_corrected_return :
    ∃ (child:Program),∀ (pre:Program) {p:Parameters} {A base:CMatrix p.n} {j scanTime preTime:ℕ}
      {b r s phys:MachineState} {old:ℕ→ℝ},
      RoundObservation p A base j b r s → RoundControls p b → execute secondSelector scanTime {b with pc:=0}=some s →
      Halted secondSelector s → accelerated p → s.indices 114016=0 → 0<s.indices 114013 →
      execute pre preTime (initialState p.n A p.delta)=some phys → Halted pre phys →
      Sim 0 (NLALiteralInputCopy.length p.n) old {s with pc:=0} {phys with pc:=0} → Clean 1 (NLALiteralInputCopy.length p.n) phys →
      ∃ (ticks m:ℕ) (last par f:MachineState) (hm:m≤p.n) (e:Fin m ↪ Fin p.n) (z:ℂ),
        let o:=response 0 (NLALiteralInputCopy.length p.n) (p.n-m) f
        execute (correctedPublication pre child) ticks (initialState p.n A p.delta)=some last ∧ Halted (correctedPublication pre child) last ∧
        m+s.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧ (p.depth=0 → (p.n-m)^1000≤p.n^947) ∧ (p.depth=1 → (p.n-m)^50≤p.n^39) ∧
        Eigensystem (childMatrix p.n m par) (p.delta/64) o ∧
        decodeOutput p.n last.memory=assembledOutput hm A s par e o z ∧ MeasuredOutput hm A p.delta s par e o z ∧
        MeasuredFactors hm A p.delta s par e o z :=by
  obtain ⟨child,C,hC,run⟩:=current_measured_return
  refine ⟨child,?_⟩
  intro pre p A base j scanTime preTime b r s phys old obs ctl scan hs acc flag bad ep hp sim clean
  let n:=p.n
  let a:=NLALiteralInputCopy.length p.n
  obtain ⟨t,u,m,v,f,shifted,par,hm,e,et,ht,ev,hv,ct,one,cu,cv,cm,pos,small,d0,d1,data,sys,mono,cut,measured,factors,ord,
    access,carry,xptr,wptr,tr,cursor,cmp⟩:=run a obs ctl scan hs acc flag bad sim clean
  let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
  have spans:=frame_spans obs.frame obs.live
  have count:=current_retained_dimension obs
  obtain ⟨c,h,last,eb,hb,cc,ch,original,rePrev,imPrev,transport,yp,zp,ym,zm,spectrum⟩:=
    current_basis_preparation hm a A s par f shifted e mono cut cm spans.nodes
      (by simpa only [Nat.mul_assoc] using spans.right) (by simpa only [Nat.mul_assoc] using spans.inverse)
      count access ⟨carry,xptr,wptr⟩ tr cursor cmp
  have first:=execute_sequence pre (correctedShiftReturn child) (initialState p.n A p.delta) phys shifted _ _ ep hp ev
  have hold:=halted_sequence pre (correctedShiftReturn child) shifted hv
  have ready:=execute_sequence (sequenceProgram pre (correctedShiftReturn child)) correctedBasisPreparation (initialState p.n A p.delta) _ last _ _ first hold eb
  have stopped:=halted_sequence (sequenceProgram pre (correctedShiftReturn child)) correctedBasisPreparation last hb
  obtain ⟨k,solved,ek,hk,ck,moved,re,im,values,basis,inverse⟩:=compute_private_bases hm (by have:=p.order;omega) a A
    s par f last p.delta e mono cut access transport cursor original yp zp ym zm z measured spectrum
  have phase:(⟨solved.registers (bank 0 8),solved.registers (bank 0 13)⟩:ℂ)=z:=
    congrArg₂ Complex.mk (re.trans rePrev) (im.trans imPrev)
  obtain ⟨ta,tb,out,ey,hy,ca,cb,mat,sp,rt,lt⟩:=finish_parent_fields hm a A s par f solved e z data ord access moved phase values basis inverse
  obtain ⟨copy,pack,published,ex,hx,co,cp,F,V,X,W⟩:=publish_after_suffixes (correctedPrepared pre child)
    (instructions 0 0 (protectShift gatherAndStore)) finishParentMatrix p.n A p.delta _ _ _ _ solved out ready stopped ek hk ey hy
  have same:=output_fields_equal (decodeOutput p.n published.memory) (assembledOutput hm A s par e (response 0 a (p.n-m) f) z)
    (F.trans mat) (V.trans sp) (X.trans rt) (W.trans lt)
  exact ⟨_,m,published,par,f,hm,e,z,ex,hx,cm,pos,small,d0,d1,sys,same,measured,factors⟩
end NLARootIndividualReference
end
