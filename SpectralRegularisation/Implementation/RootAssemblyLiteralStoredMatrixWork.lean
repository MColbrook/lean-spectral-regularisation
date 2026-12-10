module


public import SpectralRegularisation.Implementation.RootAssemblyParentStoredProductWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralWrittenBlockWork
public import SpectralRegularisation.Implementation.RootAssemblyParentOrderedShiftWork
public import SpectralRegularisation.Implementation.RootAssemblyParentOrderedReturnWork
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

def firstStore (first child:Program):=sequenceProgram (firstWrite first child) (instructions 0 0 NLARootAssemblyShiftWrite.conjugate)

/-- From the literal root, the parent physically forms the updated trailing
block and conjugates it back with two dense products. The stored matrix obeys
the assembled eigensystem and measured conditioning recurrence. -/
theorem first_stored_matrix :
    ∃ (seed first child : Program) (K C : ℝ),0<K ∧ 0<C ∧
    ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st : ℕ) (p : Parameters) (selected ready : MachineState),
     execute first (6*NLALiteralInputCopy.length n+17+3*st) (initialState n A δ)=some ready ∧ Halted first ready ∧
     execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some selected ∧
     NLARootLiteralFirstSelection.Result n A δ seed p selected ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
     (∀ i,ready.indices (bank 0 i)=selected.indices i) ∧
     (ready.indices (bank 0 120190)=0 → 0<ready.indices (bank 0 114013) →
      ∃ (t u m v a b : ℕ) (f finish written result parent packed : MachineState),
       let d:=n-m
       let len:=NLALiteralInputCopy.length n
       let ticks:=(6*len+17+3*st+1+t)+1+(3*u+1+(6*words d+21))
       execute (firstReturn first child) ticks (initialState n A δ)=some f ∧ Halted (firstReturn first child) f ∧
       execute (firstShift first child) (ticks+1+3*v) (initialState n A δ)=some finish ∧ Halted (firstShift first child) finish ∧
       execute (firstWrite first child) (ticks+1+3*v+1+3*a) (initialState n A δ)=some written ∧ Halted (firstWrite first child) written ∧
       execute (firstStore first child) (ticks+1+3*v+1+3*a+1+3*b) (initialState n A δ)=some result ∧ Halted (firstStore first child) result ∧
       a≤18*d*d+15*d+35 ∧ b≤100*(n+1)^3+24 ∧ WrittenBlock n m len parent f finish written ∧
       t≤6900*(n+1)^3 ∧ (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12) ∧
       v≤19700*(n+1)^3+3 ∧ m+selected.indices 114013=n ∧ 0<d ∧ d<n ∧ d^1000≤n^947 ∧ ParentData n m selected parent ∧ Receiver n m parent packed ∧
       Eigensystem (childMatrix n m parent) (δ/64) (response 0 len d f) ∧
       (2≤d → 0<spectralGap (childMatrix n m parent+(response 0 len d f).perturbation)) ∧
       (parent.indices 91063+2*(n*n)≤parent.indices 91064 ∧ parent.indices 91064+2*(n*n)≤parent.indices 91065) ∧ Access n m parent (viewpoint len f) ∧ Transport len f finish ∧
       let z : ℂ:=⟨finish.registers (bank 0 8),finish.registers (bank 0 13)⟩
       ‖z‖<δ/1024 ∧ (∀ i : Fin n,scoreWord selected i≤(selected.registers 114001)^2 →
         ∀ j : Fin d,δ/1048576*max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (nodes n selected) i/Real.sqrt d)≤
           ‖nodes n selected i-(2*(response 0 len d f).eigenvalues j+z)‖) ∧
       ∃ (hm:m≤n) (e:Fin m ↪ Fin n),StrictMono e ∧ (∀ k:Fin n,(∃ i,e i=k) ↔ scoreWord selected k≤(selected.registers 114001)^2) ∧
         storedParent n len result-A=(assembledOutput hm A selected parent e (response 0 len d f) z).perturbation ∧
         MeasuredOutput hm A δ selected parent e (response 0 len d f) z) := by
  obtain ⟨seed,first,child,K,C,hK,hC,all⟩:=first_shift_ordered
  refine ⟨seed,first,child,K,C,hK,hC,?_⟩
  intro n A δ hn hA hd hu
  obtain ⟨st,p,sel,g,eg,hg,es,res,clock,source,run⟩:=all n A δ hn hA hd hu
  refine ⟨st,p,sel,g,eg,hg,es,res,clock,source,?_⟩
  intro flag bad
  obtain ⟨t,u,m,v,f,finish,parent,packed,ef,hf,ex,hx,ct,one,cu,cv,cm,pos,sm,deg,data,rx,sys,gap,ord,access,tr,small,shift⟩:=run flag bad
  let len:=NLALiteralInputCopy.length n
  have hm:m≤n:=by omega
  obtain ⟨a,w,ew,hw,ca,ins,wr⟩:=write_for_products n m len hm parent f finish ord access tr
  let body:=instructions 0 0 NLARootAssemblyShiftWrite.writeTrailing
  have both:=execute_sequence (firstShift first child) body (initialState n A δ) finish w _ _ ex hx ew
  let written:=relocateState (firstShift first child).length w
  have wh:Halted (firstWrite first child) written:=halted_sequence _ _ _ hw
  have ins':MatrixInputs n len parent written:=⟨ins.offset,ins.stride,ins.size,ins.matrixAddr,ins.room,ins.basis⟩
  obtain ⟨b,y,ey,hy,cb,store⟩:=store_at_inputs hm A sel parent f finish written data wr ins'
  have allRun:=execute_sequence (firstWrite first child) (instructions 0 0 NLARootAssemblyShiftWrite.conjugate) (initialState n A δ) written y _ _ both wh ey
  obtain ⟨e,mono,cutoff,assembly⟩:=assemble_measured res hn hm pos hd hu data _ sys _ small shift
  obtain ⟨cov,rng,hq⟩:=stored_budgets res hn hd hu
  have raw:=assembly _ _ cov rng (child_pair_bound _ _ _ sys)
  have actual:ActualAssembly hm A δ sel parent e (response 0 len (n-m) f) ⟨finish.registers (bank 0 8),finish.registers (bank 0 13)⟩:=by
    simpa only [AssemblyValues,ActualAssembly,max_eq_right hq] using raw
  exact ⟨t,u,m,v,a,b,f,finish,written,_,parent,packed,ef,hf,ex,hx,both,wh,allRun,halted_sequence _ _ _ hy,ca,cb,wr,
    ct,one,cu,cv,cm,pos,sm,deg,data,rx,sys,gap,ord,access,tr,small,shift,hm,e,mono,cutoff,store e,flatten_actual hm hn _ _ _ _ e _ _ actual⟩
end NLARootAssemblyGridOrigin
end
