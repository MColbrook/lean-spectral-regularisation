module

public import SpectralRegularisation.Implementation.RootAssemblySpecifiedChildTimedPublicWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenMeasuredReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateBasesFromSimpleWork
public import SpectralRegularisation.Implementation.RootAssemblyFinishFromTriangularWork
public import SpectralRegularisation.Implementation.RootAssemblyCorrectedSuffixClockWork
public import SpectralRegularisation.Implementation.RootAssemblySpecifiedMeasuredReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedPublicReturnWork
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
open NLARootReferenceContinuation NLARootAssemblyStoredChild
open scoped Matrix.Norms.L2Operator
/-- On a positive frozen count, the parent publishes the actual child response
using the original score-word selection and the corrected projector cap. -/
theorem publish_frozen_child_timed (child:Program) (Paid:ℕ→ℝ→ℕ→Prop)
    (Post:(d:ℕ)→CMatrix d→ℝ→Output d→Prop)
    (solves:∀ (d:ℕ) (X:CMatrix d) (δ:ℝ),0<d → ‖X‖≤1 → 0<δ → δ<1/2 →
       ∃ (u:ℕ) (out:MachineState),execute child u (initialState d X δ)=some out ∧ Halted child out ∧
         Paid d δ u ∧ ChildOutput X δ (decodeOutput d out.memory) ∧ Post d X δ (decodeOutput d out.memory)):
    ∀ (pre:Program) {p:Parameters} {A:CMatrix p.n} {preTime:ℕ} {s phys:MachineState} {old:ℕ→ℝ}
      {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)},
      FrozenInstalled p A scores flags s → ‖A‖≤1 → accelerated p → (∀ i,0≤scores i) →
      (∀ i,i∈flags ↔ 4*M p<scores i) → s.registers 90000=p.delta → StoredSpans p.n s.indices →
      0<flags.card → flags.card≤paperM p.n p.depth →
      execute pre preTime (initialState p.n A p.delta)=some phys → Halted pre phys →
      Sim 0 (NLALiteralInputCopy.length p.n) old {s with pc:=0} {phys with pc:=0} → Clean 1 (NLALiteralInputCopy.length p.n) phys →
      ∃ (ticks u m:ℕ) (last par f:MachineState) (hm:m≤p.n) (e:Fin m ↪ Fin p.n) (z:ℂ),
        let o:=response 0 (NLALiteralInputCopy.length p.n) (p.n-m) f
        execute (correctedPublication pre child) ticks (initialState p.n A p.delta)=some last ∧ Halted (correctedPublication pre child) last ∧
        ticks≤2*preTime+6*u+1000000*(p.n+1)^3 ∧ Paid (p.n-m) (p.delta/64) u ∧
        m+s.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧ (p.depth=0 → (p.n-m)^1000≤p.n^947) ∧ (p.depth=1 → (p.n-m)^50≤p.n^39) ∧
        ChildOutput (childMatrix p.n m par) (p.delta/64) o ∧ Post (p.n-m) (childMatrix p.n m par) (p.delta/64) o ∧
        decodeOutput p.n last.memory=assembledOutput hm A s par e o z ∧
        StageEstimate p A (decodeOutput p.n last.memory) (childMatrix p.n m par) o :=by
  intro pre p A preTime s phys old scores flags I normA acc nonneg marked saved spans positive bound ep hp sim clean
  let n:=p.n
  let a:=NLALiteralInputCopy.length p.n
  obtain ⟨t,u,m,v,f,shifted,par,hm,e,et,ht,ev,hv,ct,paid,cv,cm,pos,small,d0,d1,data,sys,extra,mono,cut,stage,ord,
    access,carry,xptr,wptr,tr,cursor,cmp⟩:=frozen_measured_return child Paid Post solves a I normA acc nonneg marked saved spans.nodes positive bound sim clean
  let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
  obtain ⟨_,count⟩:=frozen_batch_labels s scores flags nonneg marked I.threshold I.scores I.count
  obtain ⟨c,h,last,eb,hb,cc,ch,original,rePrev,imPrev,transport,yp,zp,ym,zm,spectrum⟩:=
    current_basis_preparation hm a A s par f shifted e mono cut cm spans.nodes
      (by simpa only [Nat.mul_assoc] using spans.right) (by simpa only [Nat.mul_assoc] using spans.inverse)
      count access ⟨carry,xptr,wptr⟩ tr cursor cmp
  have first:=execute_sequence pre (correctedShiftReturn child) (initialState p.n A p.delta) phys shifted _ _ ep hp ev
  have hold:=halted_sequence pre (correctedShiftReturn child) shifted hv
  have ready:=execute_sequence (sequenceProgram pre (correctedShiftReturn child)) correctedBasisPreparation (initialState p.n A p.delta) _ last _ _ first hold eb
  have stopped:=halted_sequence (sequenceProgram pre (correctedShiftReturn child)) correctedBasisPreparation last hb
  obtain ⟨k,solved,ek,hk,ck,moved,re,im,values,basis,inverse⟩:=compute_private_bases_of_simple hm (by have:=p.order;omega) a A
    s par f last e mono cut access transport cursor original yp zp ym zm z stage.output.simple spectrum
  have phase:(⟨solved.registers (bank 0 8),solved.registers (bank 0 13)⟩:ℂ)=z:=
    congrArg₂ Complex.mk (re.trans rePrev) (im.trans imPrev)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tri,_⟩:=data
  obtain ⟨ta,tb,out,ey,hy,ca,cb,mat,sp,rt,lt⟩:=finish_parent_fields_of_triangular hm a A s par f solved e z tri ord access moved phase values basis inverse
  obtain ⟨copy,pack,published,ex,hx,co,cp,F,V,X,W⟩:=publish_after_suffixes (correctedPrepared pre child)
    (instructions 0 0 (protectShift gatherAndStore)) finishParentMatrix p.n A p.delta _ _ _ _ solved out ready stopped ek hk ey hy
  have same:=output_fields_equal (decodeOutput p.n published.memory) (assembledOutput hm A s par e (response 0 a (p.n-m) f) z)
    (F.trans mat) (V.trans sp) (X.trans rt) (W.trans lt)
  have clock:=corrected_relative_clock (k0:=preTime) (u:=u) (Nat.sub_le p.n m) ct cv cc ch ck ca cb co cp
  exact ⟨_,u,m,published,par,f,hm,e,z,ex,hx,clock,paid,cm,pos,small,d0,d1,sys,extra,same,same.symm ▸ stage⟩
end NLARootIndividualReference
end
