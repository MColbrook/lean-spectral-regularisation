module


public import SpectralRegularisation.Implementation.RootAssemblyParentBasisPointersWork
public import SpectralRegularisation.Implementation.RootAssemblyParentOrderedShiftWork
public import SpectralRegularisation.Implementation.RootAssemblyParentOrderedReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyParentShiftAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyParentReturnAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyParentShiftFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalShiftWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
 NLARootAssemblyFirstStop NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator
open NLARootAssemblyChildReceiver

theorem first_shift_bases :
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
       v≤19700*(n+1)^3+3 ∧ m+selected.indices 114013=n ∧ 0<d ∧ d<n ∧ d^1000≤n^947 ∧ ParentData n m selected parent ∧ Receiver n m parent packed ∧
       Eigensystem (childMatrix n m parent) (δ/64) (response 0 len d f) ∧
       (2≤d → 0<spectralGap (childMatrix n m parent+(response 0 len d f).perturbation)) ∧
       (parent.indices 91063+2*(n*n)≤parent.indices 91064 ∧ parent.indices 91064+2*(n*n)≤parent.indices 91065) ∧ Access n m parent (viewpoint len f) ∧ Transport len f finish ∧
       BasisCarried n selected (viewpoint len f) ∧
       (viewpoint len f).indices 31=(viewpoint len f).indices 150100+words d ∧
       (viewpoint len finish).registers 114001=(viewpoint len f).registers 114001 ∧
       let z : ℂ:=⟨finish.registers (bank 0 8),finish.registers (bank 0 13)⟩
       ‖z‖<δ/1024 ∧ ∀ i : Fin n,scoreWord selected i≤(selected.registers 114001)^2 →
         ∀ j : Fin d,δ/1048576*max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (nodes n selected) i/Real.sqrt d)≤
           ‖nodes n selected i-(2*(response 0 len d f).eigenvalues j+z)‖) := by
  obtain ⟨seed,first,child,K,C,hK,hC,all⟩:=return_basis_ordered
  refine ⟨seed,first,child,K,C,hK,hC,?_⟩
  intro n A δ hn hA hd hu
  let len:=NLALiteralInputCopy.length n
  obtain ⟨st,p,sel,g,eg,hg,es,res,clock,source,run⟩:=all n A δ hn hA hd hu
  refine ⟨st,p,sel,g,eg,hg,es,res,clock,source,?_⟩
  intro flag bad
  obtain ⟨t,u,m,f,parent,packed,ef,hf,ct,one,cu,cm,pos,small,degree,data,rx,ptr,fr,system,gap,mem,off,stride,ordered,access,carry⟩:=run flag bad
  have bad' : 0<sel.indices 114013:=by rwa [←source]
  obtain ⟨v,out,ev,hv,cv,low,hi,shift⟩:=carried_shift_frame sel (viewpoint len f) res hn hd bad' carry.toCarried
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
  have result:=valid_meaning sel f finish len (n-m) carry.toCarried (by omega) res.reference.nodes_span read
  rw [res.saved_delta] at result
  have trans : Transport len f finish := by
     refine ⟨?_,sim.stride,?_,?_⟩
     · change r.indices 0=len
       simpa only [Fin.val_zero,Nat.add_zero] using sim.offset
     · intro j hj ne
       exact (sim.idx j).trans (hi j hj ne)
     · intro j hj
       change r.memory (len+4*j)=(viewpoint len f).memory j
       simpa only [Fin.val_zero,Nat.add_zero] using (sim.memory j).trans (low j hj)
  have cursor:(viewpoint len f).indices 31=(viewpoint len f).indices 150100+words (n-m):=by
    change f.indices (bank 0 31)=f.indices (bank 0 150100)+_
    rw [fr,ptr]
  have keepReal:NLARealRegisterFrames.programRealWritesBelow parentShift 111:=by
    unfold NLARealRegisterFrames.programRealWritesBelow;decide
  have cmp:(viewpoint len finish).registers 114001=(viewpoint len f).registers 114001:=
    (sim.regs _).trans (NLARealRegisterFrames.execute_keeps_large_reals parentShift 111 v _ _ keepReal ev 114001 (by decide))
  exact ⟨t,u,m,v,f,finish,parent,packed,ef,hf,both,halted_sequence _ _ _ hr,ct,one,cu,cv,cm,pos,small,degree,data,rx,system,gap,ordered,access,trans,carry,cursor,cmp,result⟩


end NLARootAssemblyGridOrigin

end
