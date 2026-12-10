module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralBasisOrderedProvenanceWork
public import SpectralRegularisation.Implementation.RootAssemblySeparatedConditionBoundsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisSelectorFramesWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateBasisProductsWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralSpectrumMatrixWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateParentSpectrumWork
public import SpectralRegularisation.Implementation.RootAssemblyParentSpectrumOrderWork
public import SpectralRegularisation.Implementation.RootAssemblySpectrumTrailingFrameWork
public import SpectralRegularisation.Implementation.RootAssemblySpectrumProductFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralStoredMatrixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
 NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
 NLARootAssemblyFirstStop NLARootLiteralFirstSelection NLARootAssemblySpectrumWrite
open scoped Matrix.Norms.L2Operator

open NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement

/-- Strengthening of first_basis_products at its actual returned state,
retaining the original selector data needed for column compaction. -/
theorem first_basis_joint_bounds :
    ∃ (seed first child:Program) (K C:ℝ),0<K ∧ 0<C ∧
    ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st:ℕ) (p:Parameters) (sel ready:MachineState),
      execute first (6*NLALiteralInputCopy.length n+17+3*st) (initialState n A δ)=some ready ∧ Halted first ready ∧
      execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some sel ∧
      NLARootLiteralFirstSelection.Result n A δ seed p sel ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
      (∀ i,ready.indices (bank 0 i)=sel.indices i) ∧ (ready.indices (bank 0 120190)=0 → 0<ready.indices (bank 0 114013) →
        ∃ (t u m v c h:ℕ) (f shifted par valueState last:MachineState) (hm:m≤n) (e:Fin m ↪ Fin n),
          let d:=n-m
          let len:=NLALiteralInputCopy.length n
          let ticks:=(6*len+17+3*st+1+t)+1+(3*u+1+(6*words d+21))
          let time:=ticks+1+3*v+1+3*c+1+3*h
          let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
          let o:=assembledOutput hm A sel par e (response 0 len d f) z
          execute (firstReturn first child) ticks (initialState n A δ)=some f ∧ Halted (firstReturn first child) f ∧
          execute (firstShift first child) (ticks+1+3*v) (initialState n A δ)=some shifted ∧ Halted (firstShift first child) shifted ∧
          execute (firstValue first child) (ticks+1+3*v+1+3*c) (initialState n A δ)=some valueState ∧ Halted (firstValue first child) valueState ∧
          execute (firstBases first child) time (initialState n A δ)=some last ∧ Halted (firstBases first child) last ∧
          t≤6900*(n+1)^3 ∧ (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12) ∧
          v≤19700*(n+1)^3+3 ∧ c≤15*n+14*d+49 ∧ h≤100*(n+1)^3+32 ∧
          m+sel.indices 114013=n ∧ 0<d ∧ d<n ∧ d^1000≤n^947 ∧ ParentData n m sel par ∧
          Eigensystem (childMatrix n m par) (δ/64) (response 0 len d f) ∧ StrictMono e ∧
          (∀ k:Fin n,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2) ∧
          BasisSelection n sel (viewpoint len last) ∧ (par.indices 91063+2*(n*n)≤par.indices 91064 ∧ par.indices 91064+2*(n*n)≤par.indices 91065) ∧ Access n m par (viewpoint len f) ∧
          (viewpoint len f).indices 31=(viewpoint len f).indices 150100+words d ∧
          last.registers (bank 0 8)=shifted.registers (bank 0 8) ∧ last.registers (bank 0 13)=shifted.registers (bank 0 13) ∧
          NeededTransport len f last ∧ (viewpoint len last).indices 150136=basisBase n d ((viewpoint len f).indices 150100) ∧
          (viewpoint len last).indices 150137=basisBase n d ((viewpoint len f).indices 150100)+2*(n*n) ∧
          basisProductAt n len 150136 last=readMatrix par.memory (par.indices 91064) n*matrix n sel 120002 ∧
          basisProductAt n len 150137 last=matrix n sel 120003*readMatrix par.memory (par.indices 91063) n ∧
          (∀ i:Fin n,readComplex (viewpoint len last).memory (NLARootAssemblySpectrumWrite.base n d ((viewpoint len f).indices 150100)) i.val=o.eigenvalues i) ∧ 
          MeasuredOutput hm A δ sel par e (response 0 len d f) z ∧ MeasuredFactors hm A δ sel par e (response 0 len d f) z) :=by
  obtain ⟨seed,first,child,K,C,hK,hC,all⟩:=first_shift_bases
  refine ⟨seed,first,child,K,C,hK,hC,?_⟩
  intro n A δ hn hA hd hu
  obtain ⟨st,p,sel,g,eg,hg,es,res,clock,source,run⟩:=all n A δ hn hA hd hu
  refine ⟨st,p,sel,g,eg,hg,es,res,clock,source,?_⟩
  intro flag bad
  obtain ⟨t,u,m,v,f,shifted,par,packed,ef,hf,ex,hx,ct,one,cu,cv,part,pos,sm,deg,data,rx,sys,gap,ord,access,tr,carry,cursor,q,small,shift⟩:=run flag bad
  let len:=NLALiteralInputCopy.length n
  let d:=n-m
  have hm:m≤n:=by omega
  let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
  obtain ⟨e,mono,cutoff,assembly⟩:=assemble_measured res hn hm pos hd hu data _ sys _ small shift
  obtain ⟨cov,rng,hq⟩:=stored_budgets res hn hd hu
  have raw:=assembly _ _ cov rng (child_pair_bound _ _ _ sys)
  have actual:ActualAssembly hm A δ sel par e (response 0 len d f) z:=by simpa only [AssemblyValues,ActualAssembly,max_eq_right hq] using raw
  obtain ⟨c,w,ew,hw,cc,tw,re,im,parentValues,childValues⟩:=private_spectrum len sel f shifted res part e mono cutoff carry.toCarried tr cursor q
  let wp:=relocateState (firstShift first child).length w
  have composed:=execute_sequence (firstShift first child) (instructions 0 0 writeSpectrum) _ shifted w _ _ ex hx ew
  have done:Halted (firstValue first child) wp:=halted_sequence _ _ _ hw
  have trw:Transport len f wp:=⟨tw.offset,tw.stride,tw.indices,tw.memory⟩
  obtain ⟨h,last,eb,hb,cb,trb,yp,zp,ym,zm,frame,reg⟩:=private_bases len sel par f wp res access carry trw cursor
  have full:=execute_sequence (firstValue first child) (instructions 0 0 bothBases) _ wp last _ _ composed done eb
  let addr:=NLARootAssemblySpectrumWrite.base n d ((viewpoint len f).indices 150100)
  have read (k:Fin n):readComplex (viewpoint len last).memory addr k.val=readComplex (viewpoint len w).memory addr k.val:=by
    have low (j:ℕ) (hj:j<2*n):(viewpoint len last).memory (addr+j)=(viewpoint len w).memory (addr+j):=by
      apply frame;left;change addr+j<addr+2*n;omega
    have lt:=k.isLt
    exact congrArg₂ Complex.mk (low _ (by omega)) (by simpa [Nat.add_assoc] using low (2*k.val+1) (by omega))
  have cuts:(viewpoint len wp).registers 114001=sel.registers 114001:=
    (spectrum_preserves_cutoff _ _ _ ew).trans (q.trans carry.cutoff)
  obtain ⟨scorePtr,dimPtr⟩:=basis_selector_indices wp last _ eb
  have sc:(viewpoint len last).indices 114011=sel.indices 114011:=
    scorePtr.trans ((trw.indices _ (by decide) (by decide)).trans carry.scores)
  have nn:(viewpoint len last).indices 150082=n:=
    dimPtr.trans ((trw.indices _ (by decide) (by decide)).trans carry.saved)
  have scoreEnd:sel.indices 114011+2*n≤protectedEnd n sel:=by
    unfold protectedEnd NLARootAssemblyRetainedCollection.destBase;omega
  have before:(viewpoint len f).indices 31≤(viewpoint len last).indices 150136:=by
    rw [yp,cursor]
    change (viewpoint len f).indices 150100+words (n-m) ≤ (viewpoint len f).indices 150100+words (n-m)+4*(n*n)+2*n
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have selected:BasisSelection n sel (viewpoint len last):=by
    refine ⟨nn,(reg 114001 (by decide)).trans cuts,?_,?_⟩
    · intro k
      rw [sc]
      have h:(sel.indices 114011+2*k.val)<protectedEnd n sel:=by have hk:=k.isLt;omega
      exact (trb.memory _ (h.trans_le carry.frontier)).trans (carry.protectedMemory _ h)
    · rw [sc]
      exact scoreEnd.trans (carry.frontier.trans before)
  refine ⟨t,u,m,v,c,h,f,shifted,par,wp,_,hm,e,ef,hf,ex,hx,composed,done,full,halted_sequence _ _ _ hb,ct,one,cu,cv,cc,cb,
    part,pos,sm,deg,data,sys,mono,cutoff,selected,ord,access,cursor,(reg 8 (by decide)).trans re,(reg 13 (by decide)).trans im,⟨trb.offset,trb.stride,trb.indices,trb.memory⟩,yp,zp,ym,zm,?_,flatten_actual hm hn _ _ _ _ e _ _ actual,measured_factors hm _ _ _ _ e _ _ actual⟩
  intro i
  exact (read i).trans (spectrum_in_original_order hm A sel par e _ z _ addr parentValues childValues i)

end NLARootAssemblyGridOrigin
end
