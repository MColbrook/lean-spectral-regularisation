module


public import SpectralRegularisation.Implementation.RootAssemblyParentWriteAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralFlatOutputWork
public import SpectralRegularisation.Implementation.RootAssemblyParentShiftAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyParentReturnAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyParentShiftFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalShiftWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
 NLARootAssemblyFirstStop NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator
open NLARootAssemblyChildReceiver

def firstWrite (first child:Program):=sequenceProgram (firstShift first child) (instructions 0 0 NLARootAssemblyShiftWrite.writeTrailing)

/-- The complete literal prefix through writing the newly shifted trailing
matrix into the physical parent. The original upper rows and left columns are kept. -/
theorem first_written_block :
    ∃ (seed first child : Program) (K C : ℝ),0<K ∧ 0<C ∧
    ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st : ℕ) (p : Parameters) (selected ready : MachineState),
     execute first (6*NLALiteralInputCopy.length n+17+3*st) (initialState n A δ)=some ready ∧ Halted first ready ∧
     execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some selected ∧
     NLARootLiteralFirstSelection.Result n A δ seed p selected ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
     (∀ i,ready.indices (bank 0 i)=selected.indices i) ∧
     (ready.indices (bank 0 120190)=0 → 0<ready.indices (bank 0 114013) →
      ∃ (t u m v a : ℕ) (f finish written parent packed : MachineState),
       let d:=n-m
       let len:=NLALiteralInputCopy.length n
       let ticks:=(6*len+17+3*st+1+t)+1+(3*u+1+(6*words d+21))
       execute (firstReturn first child) ticks (initialState n A δ)=some f ∧ Halted (firstReturn first child) f ∧
       execute (firstShift first child) (ticks+1+3*v) (initialState n A δ)=some finish ∧ Halted (firstShift first child) finish ∧
       execute (firstWrite first child) (ticks+1+3*v+1+3*a) (initialState n A δ)=some written ∧ Halted (firstWrite first child) written ∧
       a≤18*d*d+15*d+35 ∧ WrittenBlock n m len parent f finish written ∧
       t≤6900*(n+1)^3 ∧ (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12) ∧
       v≤19700*(n+1)^3+3 ∧ m+selected.indices 114013=n ∧ 0<d ∧ d<n ∧ d^1000≤n^947 ∧ ParentData n m selected parent ∧ Receiver n m parent packed ∧
       Eigensystem (childMatrix n m parent) (δ/64) (response 0 len d f) ∧
       (2≤d → 0<spectralGap (childMatrix n m parent+(response 0 len d f).perturbation)) ∧
       Access n m parent (viewpoint len f) ∧ Transport len f finish ∧
       let z : ℂ:=⟨finish.registers (bank 0 8),finish.registers (bank 0 13)⟩
       ‖z‖<δ/1024 ∧ ∀ i : Fin n,scoreWord selected i≤(selected.registers 114001)^2 →
         ∀ j : Fin d,δ/1048576*max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (nodes n selected) i/Real.sqrt d)≤
           ‖nodes n selected i-(2*(response 0 len d f).eigenvalues j+z)‖) := by
  obtain ⟨seed,first,child,K,C,hK,hC,all⟩:=first_shift_access
  refine ⟨seed,first,child,K,C,hK,hC,?_⟩
  intro n A δ hn hA hd hu
  obtain ⟨st,p,sel,g,eg,hg,es,res,clock,source,run⟩:=all n A δ hn hA hd hu
  refine ⟨st,p,sel,g,eg,hg,es,res,clock,source,?_⟩
  intro flag bad
  obtain ⟨t,u,m,v,f,finish,parent,packed,ef,hf,ex,hx,ct,one,cu,cv,cm,pos,sm,deg,data,rx,sys,gap,access,tr,small,shift⟩:=run flag bad
  let len:=NLALiteralInputCopy.length n
  obtain ⟨a,w,ew,hw,ca,out⟩:=write_at_access n m len (by omega) parent f finish access tr
  let body:=instructions 0 0 NLARootAssemblyShiftWrite.writeTrailing
  have both:=execute_sequence (firstShift first child) body (initialState n A δ) finish w _ _ ex hx ew
  exact ⟨t,u,m,v,a,f,finish,_,parent,packed,ef,hf,ex,hx,both,halted_sequence _ _ _ hw,ca,out,
    ct,one,cu,cv,cm,pos,sm,deg,data,rx,sys,gap,access,tr,small,shift⟩

end NLARootAssemblyGridOrigin
end
