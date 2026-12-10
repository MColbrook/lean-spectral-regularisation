module

public import SpectralRegularisation.Implementation.RootAssemblyObservedPhysicalTransportWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedMeasuredReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenSpecifiedChildReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenShiftTransportWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenStageEstimateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild NLARootTerminalContinuation
  NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyChildReceiver NLARootAssemblyGridOrigin
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
open NLARootReferenceContinuation NLARootAssemblyStoredChild
open scoped Matrix.Norms.L2Operator

/-- Compose an arbitrary physical recursive solver with the corrected parent
shift and carry both of its measured quantitative estimates into the parent. -/
theorem frozen_measured_return (child:Program) (Paid:ℕ→ℝ→ℕ→Prop)
    (Post:(d:ℕ)→CMatrix d→ℝ→Output d→Prop)
    (solves:∀ (d:ℕ) (X:CMatrix d) (δ:ℝ),0<d → ‖X‖≤1 → 0<δ → δ<1/2 →
       ∃ (u:ℕ) (out:MachineState),execute child u (initialState d X δ)=some out ∧ Halted child out ∧
         Paid d δ u ∧ ChildOutput X δ (decodeOutput d out.memory) ∧ Post d X δ (decodeOutput d out.memory)):
    ∀ {p:Parameters} {A:CMatrix p.n} {s phys:MachineState} {old:ℕ→ℝ} (a:ℕ) {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)},
      FrozenInstalled p A scores flags s → ‖A‖≤1 → accelerated p → (∀ i,0≤scores i) →
      (∀ i,i∈flags ↔ 4*M p<scores i) → s.registers 90000=p.delta → s.indices 120004+2*p.n≤s.indices 31 →
      0<flags.card → flags.card≤paperM p.n p.depth →
      Sim 0 a old {s with pc:=0} {phys with pc:=0} → Clean 1 a phys →
      ∃ (t u m v:ℕ) (f shifted parent:MachineState) (hm:m≤p.n) (e:Fin m ↪ Fin p.n),
        let d:=p.n-m
        let startTime:=t+1+(3*u+1+(6*words d+21))
        let o:=response 0 a d f
        let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
        execute (roundReturn 0 1 child) startTime {phys with pc:=0}=some f ∧ Halted (roundReturn 0 1 child) f ∧
        execute (correctedShiftReturn child) (startTime+1+3*v) {phys with pc:=0}=some shifted ∧ Halted (correctedShiftReturn child) shifted ∧
        t≤6900*(p.n+1)^3 ∧ Paid d (p.delta/64) u ∧
        v≤19700*(p.n+1)^3+3 ∧ m+s.indices 114013=p.n ∧ 0<d ∧ d<p.n ∧
        (p.depth=0 → d^1000≤p.n^947) ∧ (p.depth=1 → d^50≤p.n^39) ∧
        FrozenParentData p flags m s parent ∧ ChildOutput (childMatrix p.n m parent) (p.delta/64) o ∧ Post d (childMatrix p.n m parent) (p.delta/64) o ∧
        StrictMono e ∧ (∀ k:Fin p.n,(∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2) ∧
        StageEstimate p A (assembledOutput hm A s parent e o z) (childMatrix p.n m parent) o ∧
        (parent.indices 91063+2*(p.n*p.n)≤parent.indices 91064 ∧ parent.indices 91064+2*(p.n*p.n)≤parent.indices 91065) ∧
        Access p.n m parent (viewpoint a f) ∧ Carried p.n s (viewpoint a f) ∧
        (viewpoint a f).indices 120002=s.indices 120002 ∧ (viewpoint a f).indices 120003=s.indices 120003 ∧
        Transport a f shifted ∧ (viewpoint a f).indices 31=(viewpoint a f).indices 150100+words d ∧
        (viewpoint a shifted).registers 114001=(viewpoint a f).registers 114001 :=by
  intro p A s phys old a scores flags I normA acc nonneg marked saved nodeSpan positive bound sim clean
  obtain ⟨t,u,m,f,par,packed,et,ht,ct,paid,cm,pos,small,d0,d1,data,place,recv,system,post,off,stride,ptr,fr,mem,ix,re,snap,x,w⟩:=
    return_frozen_child child Paid Post solves 0 1 (by decide) a I normA acc nonneg marked saved positive bound (by simpa only [Fin.val_zero,Nat.add_zero] using sim) clean
  have cmWord:m+s.indices 114013=p.n:=by rwa [I.count]
  have bad:0<s.indices 114013:=by rwa [I.count]
  have mem0 (i:ℕ) (lt:i<packed.indices 31):f.memory (a+4*i)=packed.memory i:=by
    simpa only [Fin.val_zero,Nat.add_zero] using mem i lt
  obtain ⟨access,carry,xptr,wptr⟩:=return_frame_from_words cmWord place recv ptr fr mem0 ix re snap x w
  obtain ⟨v,out,ev,hv,cv,transport,cut,sep⟩:=frozen_parent_shift_transport I normA nonneg marked saved nodeSpan bad (p.n-m) a (by omega) f
    (by simpa only [Fin.val_zero,Nat.add_zero] using off) stride carry
  let shifted:=relocateState (roundReturn 0 1 child).length out
  let z:ℂ:=⟨out.registers (bank 0 8),out.registers (bank 0 13)⟩
  have hm:m≤p.n:=by omega
  have tick:=execute_sequence (roundReturn 0 1 child) (instructions 0 0 parentShift) {phys with pc:=0} f out _ _ et ht ev
  obtain ⟨test,_⟩:=frozen_batch_labels s scores flags nonneg marked I.threshold I.scores I.count
  obtain ⟨e,mono,selected,stage⟩:=frozen_stage_estimate I normA acc hm pos small d0 d1 data _ system z sep.1
    (fun i hi=>sep.2 i ((test i).mpr hi))
  have chosen (i:Fin p.n):(∃ k,e k=i) ↔ scoreWord s i≤(s.registers 114001)^2:=(selected i).trans (test i).symm
  have cursor:(viewpoint a f).indices 31=(viewpoint a f).indices 150100+words (p.n-m):=by
    change f.indices (bank 0 31)=f.indices (bank 0 150100)+_
    rw [fr,ptr]
  have changeView:Transport a f shifted:=⟨transport.offset,transport.stride,transport.indices,transport.memory⟩
  exact ⟨t,u,m,v,f,shifted,par,hm,e,et,ht,tick,halted_sequence _ _ _ hv,ct,paid,cv,cmWord,pos,small,d0,d1,
    data,system,post,mono,chosen,stage,place.ordered,access,carry,xptr,wptr,changeView,cursor,cut⟩
end NLARootIndividualReference
end
