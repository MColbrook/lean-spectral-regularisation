module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenPrivateDescentWork
public import SpectralRegularisation.Implementation.RootAssemblyGeneralChildMeasuredWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedPrivateReturnWork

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
open NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators Classical

/-- Execute any fixed recursively specified ordinary solver from a genuine
corrected retained exit. Its measured runtime and additional declared output
predicate are transferred from the real child memory to the parent's response. -/
theorem return_frozen_child (child:Program) (Paid:ℕ→ℝ→ℕ→Prop)
    (Post:(d:ℕ)→CMatrix d→ℝ→Output d→Prop)
    (solves:∀ (d:ℕ) (X:CMatrix d) (δ:ℝ),0<d → ‖X‖≤1 → 0<δ → δ<1/2 →
       ∃ (u:ℕ) (out:MachineState),execute child u (initialState d X δ)=some out ∧ Halted child out ∧
         Paid d δ u ∧ ChildOutput X δ (decodeOutput d out.memory) ∧ Post d X δ (decodeOutput d out.memory)):
    ∀ (l k:Fin 4) (ne:l≠k) (a:ℕ) {p:Parameters} {A:CMatrix p.n} {s phys:MachineState} {old:ℕ→ℝ}
      {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)},
      FrozenInstalled p A scores flags s → ‖A‖≤1 → accelerated p →
      (∀ i,0≤scores i) → (∀ i,i∈flags ↔ 4*M p<scores i) → s.registers 90000=p.delta →
      0<flags.card → flags.card≤paperM p.n p.depth →
      Sim l (a+l.val) old {s with pc:=0} {phys with pc:=0} → Clean k a phys →
      ∃ (t u m:ℕ) (f parent packed:MachineState),
        let d:=p.n-m
        execute (roundReturn l k child) (t+1+(3*u+1+(6*words d+21))) {phys with pc:=0}=some f ∧
        Halted (roundReturn l k child) f ∧ t≤6900*(p.n+1)^3 ∧
        Paid d (p.delta/64) u ∧
        m+flags.card=p.n ∧ 0<d ∧ d<p.n ∧ (p.depth=0 → d^1000≤p.n^947) ∧ (p.depth=1 → d^50≤p.n^39) ∧
        FrozenParentData p flags m s parent ∧ OrderedPlacement p.n parent packed ∧ Receiver p.n m parent packed ∧
        ChildOutput (childMatrix p.n m parent) (p.delta/64) (response l a d f) ∧
        Post d (childMatrix p.n m parent) (p.delta/64) (response l a d f) ∧
        f.indices 0=a+l.val ∧ f.indices 2=4 ∧ f.indices (bank l 150100)=packed.indices 31 ∧
        f.indices (bank l 31)=packed.indices 31+words d ∧
        (∀ i,i<packed.indices 31 → f.memory (a+l.val+4*i)=packed.memory i) ∧
        (∀ i,i≠31 → i≠150100 → f.indices (bank l i)=packed.indices i) ∧
        (∀ i,f.registers (bank l i)=packed.registers i) ∧ Snapshot p.n s packed ∧
        packed.indices 120002=s.indices 120002 ∧ packed.indices 120003=s.indices 120003 :=by
  intro l k ne a p A s phys old scores flags I normA acc nonneg marked saved positive bound sim clean
  obtain ⟨t,m,w,parent,packed,ew,hw,ct,cm,pos,small,powb,powc,dim,data,place,recv,norm,hδ,hδ',ch,pm,pi,pr,_,snap⟩:=
    frozen_private_descent l k ne a I normA acc nonneg marked saved positive bound sim clean
  let X:=childMatrix p.n m parent
  let d:=p.n-m
  obtain ⟨u,last,ex,hx,paid,system,post⟩:=solves d X (p.delta/64) pos norm hδ hδ'
  obtain ⟨v,ev,hv,off,stride,ptr,front,eq,frame,ix,regs⟩:=
    call_return l k ne a d (initialState d X (p.delta/64)) last w child u ch dim ex hx
  have run:=execute_sequence (roundDescent l k) (callAndReturn l k child) {phys with pc:=0} w v _ _ ew hw ev
  let f:=relocateState (roundDescent l k).length v
  have out:response l a d f=decodeOutput d last.memory:=eq
  refine ⟨t,u,m,f,parent,packed,run,halted_sequence _ _ _ hv,ct,paid,cm,pos,small,powb,powc,
    data,place,recv,?_,?_,off,stride,ptr.trans (pi 31),front.trans (congrArg (·+words d) (pi 31)),?_,?_,?_,snap⟩
  · rw [out];exact system
  · rw [out];exact post
  · intro i hi;exact (frame i (by rwa [pi])).trans (pm i)
  · intro i h1 h2;exact (ix i h1 h2).trans (pi i)
  · intro i;exact (regs i).trans (pr i)
end NLARootIndividualReference
end
