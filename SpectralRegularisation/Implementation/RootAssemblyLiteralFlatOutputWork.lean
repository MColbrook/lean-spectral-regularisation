module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralActualValuesWork
public import SpectralRegularisation.Implementation.RootAssemblyParentFlatWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralParentValuesWork
public import SpectralRegularisation.Implementation.RootAssemblyParentBudgetsWork
public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalDecompositionWork
public import SpectralRegularisation.Implementation.RootAssemblyParentEvaluatedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
 NLARootAssemblyFirstStop NLARootLiteralFirstSelection
open NLAMatrixMemoryRefinement NLARootAssemblyRetainedCoordinates NLARootAssemblyBasisProjectors
open scoped Matrix.Norms.L2Operator BigOperators

def assembledOutput {n m : ℕ} (hm : m≤n) (A : CMatrix n) (s par : MachineState)
    (e : Fin m ↪ Fin n) (o : Output (n-m)) (z : ℂ) : Output n :=
  let q:=cut hm
  let rot:=fun M:CMatrix n=>M.submatrix q q
  let S:=readMatrix par.memory (par.indices 91063) n
  let J:=readMatrix par.memory (par.indices 91064) n
  let T:=rot (readMatrix par.memory (par.indices 91065) n)
  let Y:=J*matrix n s 120002
  let Z:=matrix n s 120003*S
  let X:CMatrix m:=fun a i=>Y (q (.inl a)) (e i)
  let W:CMatrix m:=fun i a=>Z (e i) (q (.inl a))
  let v:=nodes n s ∘ e
  let w:=fun j=>2*o.eigenvalues j+z
  let K:=W*T.toBlocks₁₂*o.eigenbasis
  let D:Matrix (Fin m) (Fin (n-m)) ℂ:=fun i j=>K i j/(w j-v i)
  let Y':=rot S*fromBlocks X (X*D) 0 o.eigenbasis
  let Z':=fromBlocks W (-(D*o.inverseEigenbasis)) 0 o.inverseEigenbasis*rot J
  let M:=rot S*fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ 0 (newBlock n m par o z)*rot J
  let vals:=Sum.elim v w
  flatOutput q A M Y' Z' vals

def MeasuredOutput {n m : ℕ} (hm : m≤n) (A : CMatrix n) (δ : ℝ) (s par : MachineState)
    (e : Fin m ↪ Fin n) (o : Output (n-m)) (z : ℂ) : Prop :=
  let out:=assembledOutput hm A s par e o z
  let L:=s.indices 91010
  let Mc:=1/spectralGap (childMatrix n m par+o.perturbation)
  let Q:=s.registers 114001
  let mass:=262144*Q*Real.sqrt ((n:ℝ)*L)*∑ j,‖P o.eigenbasis o.inverseEigenbasis j‖
  let gaps:=max Q (max (Mc/2) (1048576*n/δ))
  ‖out.perturbation‖<δ ∧ Function.Injective out.eigenvalues ∧ out.eigenbasis*out.inverseEigenbasis=1 ∧
  out.inverseEigenbasis*out.eigenbasis=1 ∧ A+out.perturbation=out.eigenbasis*diagonal out.eigenvalues*out.inverseEigenbasis ∧
  0<spectralGap (A+out.perturbation) ∧ eigenbasisConditionNumber (A+out.perturbation)/spectralGap (A+out.perturbation)≤mass*gaps

theorem flatten_actual {n m : ℕ} (hm:m≤n) (hn:2≤n) (A:CMatrix n) (δ:ℝ) (s par:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ) (h:ActualAssembly hm A δ s par e o z) :
    MeasuredOutput hm A δ s par e o z := by
  obtain ⟨pert,xw,wx,diagonal,inj,pairs,mass⟩:=h
  exact flat_correct hn (cut hm) A _ _ _ _ δ _ _ pert xw wx diagonal inj pairs mass

/-- The measured conditioning recurrence in the original coordinate order, for
the explicit output formulas. The executed prefix returns the adaptive shift. -/
theorem first_measured_output :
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
       let z : ℂ:=⟨finish.registers (bank 0 8),finish.registers (bank 0 13)⟩
       ‖z‖<δ/1024 ∧ (∀ i : Fin n,scoreWord selected i≤(selected.registers 114001)^2 →
         ∀ j : Fin d,δ/1048576*max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (nodes n selected) i/Real.sqrt d)≤
           ‖nodes n selected i-(2*(response 0 len d f).eigenvalues j+z)‖) ∧
       ∃ (hm:m≤n) (e:Fin m ↪ Fin n),StrictMono e ∧
        (∀ k:Fin n,(∃ i,e i=k) ↔ scoreWord selected k≤(selected.registers 114001)^2) ∧
        MeasuredOutput hm A δ selected parent e (response 0 len d f) z) := by
  obtain ⟨seed,first,child,K,C,hK,hC,all⟩:=first_actual_assembly
  refine ⟨seed,first,child,K,C,hK,hC,?_⟩
  intro n A δ hn hA hd hu
  obtain ⟨st,p,sel,g,eg,hg,es,res,clock,source,run⟩:=all n A δ hn hA hd hu
  refine ⟨st,p,sel,g,eg,hg,es,res,clock,source,?_⟩
  intro flag bad
  obtain ⟨t,u,m,v,f,finish,parent,packed,ef,hf,ex,hx,ct,one,cu,cv,cm,pos,sm,deg,data,rx,sys,gap,small,shift,hm,e,mono,cutoff,assembly⟩:=run flag bad
  exact ⟨t,u,m,v,f,finish,parent,packed,ef,hf,ex,hx,ct,one,cu,cv,cm,pos,sm,deg,data,rx,sys,gap,small,shift,hm,e,mono,cutoff,flatten_actual hm hn _ _ _ _ e _ _ assembly⟩

end NLARootAssemblyGridOrigin
end
