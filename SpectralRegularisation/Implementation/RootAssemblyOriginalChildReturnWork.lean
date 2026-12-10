module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralPhysicalChildWork
public import SpectralRegularisation.Implementation.RootAssemblyPositiveChildOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootAssemblyPrivateReturn
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateDescent
open scoped Matrix.Norms.L2Operator

def firstReturn (first child : Program) :=
  sequenceProgram (sequenceProgram first (packetProgram 0 1)) (callAndReturn 0 1 child)

/-- Literal execution of the root selector, extraction of H/2, child
solve on every positive child order, and transfer of all four child
outputs to an address in the parent state. -/
theorem first_actual_child_return :
    ∃ (seed first child : Program) (K C : ℝ),0<K ∧ 0<C ∧
    ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st : ℕ) (p : Parameters) (selected ready : MachineState),
     execute first (6*NLALiteralInputCopy.length n+17+3*st) (initialState n A δ)=some ready ∧ Halted first ready ∧
     execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some selected ∧
     NLARootLiteralFirstSelection.Result n A δ seed p selected ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
     (∀ i,ready.indices (bank 0 i)=selected.indices i) ∧
     (ready.indices (bank 0 120190)=0 → 0<ready.indices (bank 0 114013) →
      ∃ (t u m : ℕ) (f parent packed : MachineState),
       let d:=n-m
       let len:=NLALiteralInputCopy.length n
       execute (firstReturn first child) ((6*len+17+3*st+1+t)+1+(3*u+1+(6*words d+21)))
         (initialState n A δ)=some f ∧ Halted (firstReturn first child) f ∧
       t≤6900*(n+1)^3 ∧ (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12) ∧
       m+selected.indices 114013=n ∧ 0<d ∧ d<n ∧ d^1000≤n^947 ∧ Receiver n m parent packed ∧
       f.indices (bank 0 150100)=packed.indices 31 ∧ f.indices (bank 0 31)=packed.indices 31+words d ∧
       Eigensystem (childMatrix n m parent) (δ/64) (response 0 len d f) ∧
       (2≤d → 0<spectralGap (childMatrix n m parent+(response 0 len d f).perturbation)) ∧
       (∀ i,i<packed.indices 31 → f.memory (len+4*i)=packed.memory i)) := by
  obtain ⟨seed,first,K,hK,_,all⟩:=literal_stopped_child
  obtain ⟨child,C,hC,solves⟩:=admissible_child
  refine ⟨seed,first,child,K,C,hK,hC,?_⟩
  intro n A δ hn hA hd hu
  let len:=NLALiteralInputCopy.length n
  obtain ⟨st,p,sel,g,eg,hg,es,res,clock,source,run⟩:=all n A δ hn hA hd hu
  refine ⟨st,p,sel,g,eg,hg,es,res,clock,source,?_⟩
  intro flag bad
  obtain ⟨t,m,w,parent,packed,ew,hw,ct,cm,pos,small,powb,dim,r,norm,hδ,hδ',ch,pm,pi,_,_⟩:=run flag bad
  let X:=childMatrix n m parent
  let d:=n-m
  obtain ⟨u,last,ex,halt,single,cb,system,gap⟩:=solves d X (δ/64) pos norm hδ hδ'
  obtain ⟨v,ev,hv,_,_,where_,fr,eq,frame,_,_⟩:=
     call_return 0 1 (by decide) len d (initialState d X (δ/64)) last w child u ch dim ex halt
  have full:=execute_sequence (sequenceProgram first (packetProgram 0 1)) (callAndReturn 0 1 child)
    (initialState n A δ) w v _ _ ew hw ev
  let f:=relocateState (sequenceProgram first (packetProgram 0 1)).length v
  have obj : response 0 len d f=decodeOutput d last.memory:=eq
  refine ⟨t,u,m,f,parent,packed,full,halted_sequence _ _ _ hv,ct,single,cb,cm,pos,small,powb,r,
    where_.trans (pi 31),fr.trans (congrArg (·+words d) (pi 31)),?_,?_,?_⟩
  · rw [obj];exact system
  · rw [obj];exact gap
  · intro i hi
    have low:=frame i (by rwa [pi])
    exact low.trans (pm i)

end NLARootAssemblyPrivateReturn
end
