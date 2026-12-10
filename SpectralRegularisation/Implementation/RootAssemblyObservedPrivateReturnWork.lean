module

public import SpectralRegularisation.Implementation.RootAssemblyObservedPrivateDescentWork
public import SpectralRegularisation.Implementation.RootAssemblyPositiveChildOutputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 1100000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild
  NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyChildReceiver NLARootAssemblyGridOrigin
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
open scoped Matrix.Norms.L2Operator BigOperators Classical

def roundReturn (l k:Fin 4) (child:Program):=sequenceProgram (roundDescent l k) (callAndReturn l k child)

/-- After a real corrected rescan at either accelerated depth, one fixed child
solver is invoked on the literal H/2, delta/64 input on the distinct lane.
The parent reads all four output fields from the address of this call. -/
theorem current_private_return :
    ∃ (child:Program) (C:ℝ), 0<C ∧ ∀ (l k:Fin 4) (ne:l≠k) (a:ℕ) {p:Parameters} {A base:CMatrix p.n}
      {j scanTime:ℕ} {before r s phys:MachineState} {old:ℕ→ℝ},
      RoundObservation p A base j before r s → RoundControls p before →
      execute secondSelector scanTime {before with pc:=0}=some s → Halted secondSelector s →
      accelerated p → s.indices 114016=0 → 0<s.indices 114013 →
      Sim l (a+l.val) old {s with pc:=0} {phys with pc:=0} → Clean k a phys →
      ∃ (t u m:ℕ) (f parent packed:MachineState),
        let d:=p.n-m
        execute (roundReturn l k child) (t+1+(3*u+1+(6*words d+21))) {phys with pc:=0}=some f ∧
        Halted (roundReturn l k child) f ∧ t≤6900*(p.n+1)^3 ∧
        (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(p.delta/64)))^12) ∧
        m+s.indices 114013=p.n ∧ 0<d ∧ d<p.n ∧ (p.depth=0 → d^1000≤p.n^947) ∧ (p.depth=1 → d^50≤p.n^39) ∧
        ParentData p.n m s parent ∧ OrderedPlacement p.n parent packed ∧ Receiver p.n m parent packed ∧
        Eigensystem (childMatrix p.n m parent) (p.delta/64) (response l a d f) ∧
        (2≤d → 0<spectralGap (childMatrix p.n m parent+(response l a d f).perturbation)) ∧
        f.indices 0=a+l.val ∧ f.indices 2=4 ∧ f.indices (bank l 150100)=packed.indices 31 ∧
        f.indices (bank l 31)=packed.indices 31+words d ∧
        (∀ i,i<packed.indices 31 → f.memory (a+l.val+4*i)=packed.memory i) ∧
        (∀ i,i≠31 → i≠150100 → f.indices (bank l i)=packed.indices i) ∧
        (∀ i,f.registers (bank l i)=packed.registers i) ∧ Snapshot p.n s packed ∧
        packed.indices 120002=s.indices 120002 ∧ packed.indices 120003=s.indices 120003 :=by
  obtain ⟨child,C,hC,solves⟩:=admissible_child
  refine ⟨child,C,hC,?_⟩
  intro l k ne a p A base j scanTime before r s phys old obs ctl scan halt acc flag bad sim clean
  obtain ⟨t,m,w,parent,packed,ew,hw,ct,cm,pos,small,powb,powc,dim,data,place,recv,norm,hδ,hδ',ch,pm,pi,pr,_,snap,_⟩:=
    current_private_descent l k ne a obs ctl scan halt acc flag bad sim clean
  let X:=childMatrix p.n m parent
  let d:=p.n-m
  obtain ⟨u,last,ex,hx,one,time,system,gap⟩:=solves d X (p.delta/64) pos norm hδ hδ'
  obtain ⟨v,ev,hv,off,stride,ptr,front,eq,frame,ix,regs⟩:=
    call_return l k ne a d (initialState d X (p.delta/64)) last w child u ch dim ex hx
  have run:=execute_sequence (roundDescent l k) (callAndReturn l k child) {phys with pc:=0} w v _ _ ew hw ev
  let f:=relocateState (roundDescent l k).length v
  have out:response l a d f=decodeOutput d last.memory:=eq
  refine ⟨t,u,m,f,parent,packed,run,halted_sequence _ _ _ hv,ct,one,time,cm,pos,small,powb,powc,
    data,place,recv,?_,?_,off,stride,ptr.trans (pi 31),front.trans (congrArg (·+words d) (pi 31)),?_,?_,?_,snap⟩
  · rw [out];exact system
  · rw [out];exact gap
  · intro i hi;exact (frame i (by rwa [pi])).trans (pm i)
  · intro i h1 h2;exact (ix i h1 h2).trans (pi i)
  · intro i;exact (regs i).trans (pr i)
end NLARootIndividualReference
end
