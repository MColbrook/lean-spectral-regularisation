module


public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalReturnFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
 NLARootAssemblyFirstStop NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator

def firstShift (first child : Program) := sequenceProgram (firstReturn first child) (instructions 0 0 parentShift)

/-- From the literal matrix input, reach the original selector. On its
stopping branch with a positive exceptional dimension, execute the actual
child, read its returned eigenvalues, and compute the adaptive shift against
every old eigenvalue which meets the original squared cutoff. -/
theorem first_actual_shift :
    ∃ (seed first child : Program) (K C : ℝ),0<K ∧ 0<C ∧
    ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st : ℕ) (p : Parameters) (selected ready : MachineState),
     execute first (6*NLALiteralInputCopy.length n+17+3*st) (initialState n A δ)=some ready ∧ Halted first ready ∧
     execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some selected ∧
     NLARootLiteralFirstSelection.Result n A δ seed p selected ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
     (∀ i,ready.indices (bank 0 i)=selected.indices i) ∧
     (ready.indices (bank 0 120190)=0 → 0<ready.indices (bank 0 114013) →
      ∃ (t u m v : ℕ) (f finish parent packed : MachineState),
       let d:=n-m
       let len:=NLALiteralInputCopy.length n
       let ticks:=(6*len+17+3*st+1+t)+1+(3*u+1+(6*words d+21))
       execute (firstReturn first child) ticks (initialState n A δ)=some f ∧ Halted (firstReturn first child) f ∧
       execute (firstShift first child) (ticks+1+3*v) (initialState n A δ)=some finish ∧ Halted (firstShift first child) finish ∧
       t≤6900*(n+1)^3 ∧ (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12) ∧
       v≤19700*(n+1)^3+3 ∧ m+selected.indices 114013=n ∧ 0<d ∧ d<n ∧ d^1000≤n^947 ∧ Receiver n m parent packed ∧
       Eigensystem (childMatrix n m parent) (δ/64) (response 0 len d f) ∧
       (2≤d → 0<spectralGap (childMatrix n m parent+(response 0 len d f).perturbation)) ∧
       let z : ℂ:=⟨finish.registers (bank 0 8),finish.registers (bank 0 13)⟩
       ‖z‖<δ/1024 ∧ ∀ i : Fin n,scoreWord selected i≤(selected.registers 114001)^2 →
         ∀ j : Fin d,δ/1048576*max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (nodes n selected) i/Real.sqrt d)≤
           ‖nodes n selected i-(2*(response 0 len d f).eigenvalues j+z)‖) := by
  obtain ⟨seed,first,child,K,C,hK,hC,all⟩:=first_return_framed
  refine ⟨seed,first,child,K,C,hK,hC,?_⟩
  intro n A δ hn hA hd hu
  let len:=NLALiteralInputCopy.length n
  obtain ⟨st,p,sel,g,eg,hg,es,res,clock,source,run⟩:=all n A δ hn hA hd hu
  refine ⟨st,p,sel,g,eg,hg,es,res,clock,source,?_⟩
  intro flag bad
  obtain ⟨t,u,m,f,parent,packed,ef,hf,ct,one,cu,cm,pos,small,degree,rx,ptr,fr,system,gap,mem,off,stride,carry⟩:=run flag bad
  have bad' : 0<sel.indices 114013:=by rwa [←source]
  obtain ⟨v,out,ev,hv,cv,shift⟩:=carried_shift sel (viewpoint len f) res hn hd bad' carry
  obtain ⟨r,er,hr,sim,_⟩:=run_private 0 len parentShift (viewpoint len f) {f with pc:=0} out v
    (viewpoint_sim len f off stride) ev hv
  have both:=execute_sequence (firstReturn first child) (instructions 0 0 parentShift) (initialState n A δ)
    f r _ _ ef hf er
  let finish:=relocateState (firstReturn first child).length r
  have rz : Complex.mk (finish.registers (bank 0 8)) (finish.registers (bank 0 13))=⟨out.registers 8,out.registers 13⟩ :=
    congrArg₂ Complex.mk (sim.regs 8) (sim.regs 13)
  have read : ValidShift (restored (viewpoint len f)) (viewpoint len finish):=by
    unfold ValidShift at shift ⊢
    change ‖Complex.mk (finish.registers (bank 0 8)) (finish.registers (bank 0 13))‖<_ ∧ _
    rw [rz]
    simpa only [viewpoint,rz] using shift
  have result:=valid_meaning sel f finish len (n-m) carry (by omega) res.reference.nodes_span read
  rw [res.saved_delta] at result
  exact ⟨t,u,m,v,f,finish,parent,packed,ef,hf,both,halted_sequence _ _ _ hr,ct,one,cu,cv,cm,pos,small,degree,rx,system,gap,result⟩

end NLARootAssemblyGridOrigin
end
