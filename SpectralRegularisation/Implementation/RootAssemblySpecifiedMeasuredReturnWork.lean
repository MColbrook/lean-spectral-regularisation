module

public import SpectralRegularisation.Implementation.RootAssemblyObservedPhysicalTransportWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedMeasuredReturnWork
public import SpectralRegularisation.Implementation.RootAssemblySpecifiedChildReturnWork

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
open scoped Matrix.Norms.L2Operator

/-- Compose an arbitrary physical recursive solver with the corrected parent
shift and carry both of its measured quantitative estimates into the parent. -/
theorem specified_measured_return (child:Program) (Paid:ℕ→ℝ→ℕ→Prop)
    (Post:(d:ℕ)→CMatrix d→ℝ→Output d→Prop)
    (solves:∀ (d:ℕ) (X:CMatrix d) (δ:ℝ),0<d → ‖X‖≤1 → 0<δ → δ<1/2 →
       ∃ (u:ℕ) (out:MachineState),execute child u (initialState d X δ)=some out ∧ Halted child out ∧
         Paid d δ u ∧ ChildOutput X δ (decodeOutput d out.memory) ∧ Post d X δ (decodeOutput d out.memory)):
    ∀ {p:Parameters} {A base:CMatrix p.n} {j scanTime:ℕ} {b r s phys:MachineState}
      {old:ℕ→ℝ} (a:ℕ),
      RoundObservation p A base j b r s → RoundControls p b → execute secondSelector scanTime {b with pc:=0}=some s →
      Halted secondSelector s → accelerated p → s.indices 114016=0 → 0<s.indices 114013 →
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
        ParentData p.n m s parent ∧ ChildOutput (childMatrix p.n m parent) (p.delta/64) o ∧ Post d (childMatrix p.n m parent) (p.delta/64) o ∧
        StrictMono e ∧ (∀ k:Fin p.n,(∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2) ∧
        MeasuredOutput hm A p.delta s parent e o z ∧ MeasuredFactors hm A p.delta s parent e o z ∧
        (parent.indices 91063+2*(p.n*p.n)≤parent.indices 91064 ∧ parent.indices 91064+2*(p.n*p.n)≤parent.indices 91065) ∧
        Access p.n m parent (viewpoint a f) ∧ Carried p.n s (viewpoint a f) ∧
        (viewpoint a f).indices 120002=s.indices 120002 ∧ (viewpoint a f).indices 120003=s.indices 120003 ∧
        Transport a f shifted ∧ (viewpoint a f).indices 31=(viewpoint a f).indices 150100+words d ∧
        (viewpoint a shifted).registers 114001=(viewpoint a f).registers 114001 :=by
  intro p A base j scanTime b r s phys old a obs ctl scan halt acc flag bad sim clean
  obtain ⟨t,u,m,f,par,packed,et,ht,ct,paid,cm,pos,small,d0,d1,data,place,recv,system,post,off,stride,ptr,fr,mem,ix,re,snap,x,w⟩:=
    return_specified_child child Paid Post solves 0 1 (by decide) a obs ctl scan halt acc flag bad (by simpa only [Fin.val_zero,Nat.add_zero] using sim) clean
  have mem0 (i:ℕ) (lt:i<packed.indices 31):f.memory (a+4*i)=packed.memory i:=by
    simpa only [Fin.val_zero,Nat.add_zero] using mem i lt
  obtain ⟨access,carry,xptr,wptr⟩:=return_frame_from_words cm place recv ptr fr mem0 ix re snap x w
  obtain ⟨v,out,ev,hv,cv,transport,cut,sep⟩:=corrected_parent_shift_transport obs ctl scan bad (p.n-m) a (by omega) f
    (by simpa only [Fin.val_zero,Nat.add_zero] using off) stride carry
  let shifted:=relocateState (roundReturn 0 1 child).length out
  let z:ℂ:=⟨out.registers (bank 0 8),out.registers (bank 0 13)⟩
  have hm:m≤p.n:=by omega
  have tick:=execute_sequence (roundReturn 0 1 child) (instructions 0 0 parentShift) {phys with pc:=0} f out _ _ et ht ev
  obtain ⟨e,mono,chosen,measured,factors⟩:=general_child_measured_output obs ctl scan halt acc flag hm pos data _ system z sep.1 sep.2
  have cursor:(viewpoint a f).indices 31=(viewpoint a f).indices 150100+words (p.n-m):=by
    change f.indices (bank 0 31)=f.indices (bank 0 150100)+_
    rw [fr,ptr]
  have changeView:Transport a f shifted:=⟨transport.offset,transport.stride,transport.indices,transport.memory⟩
  exact ⟨t,u,m,v,f,shifted,par,hm,e,et,ht,tick,halted_sequence _ _ _ hv,ct,paid,cv,cm,pos,small,d0,d1,
    data,system,post,mono,chosen,measured,factors,place.ordered,access,carry,xptr,wptr,changeView,cursor,cut⟩
end NLARootIndividualReference
end
