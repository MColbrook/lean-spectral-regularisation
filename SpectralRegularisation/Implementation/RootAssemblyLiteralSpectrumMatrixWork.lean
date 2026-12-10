module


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

def firstValue (first child:Program):=sequenceProgram (firstShift first child) (instructions 0 0 writeSpectrum)
def firstValueBlock (first child:Program):=sequenceProgram (firstValue first child) (instructions 0 0 NLARootAssemblyShiftWrite.writeTrailing)
def firstValueMatrix (first child:Program):=sequenceProgram (firstValueBlock first child) (instructions 0 0 NLARootAssemblyShiftWrite.conjugate)

def storedValues (n a:ℕ) (f:MachineState) (i:Fin n):ℂ:=
  readComplex (viewpoint a f).memory ((viewpoint a f).indices 150122+2*(n*n)) i.val

theorem first_spectrum_matrix :
    ∃ (seed first child:Program) (K C:ℝ),0<K ∧ 0<C ∧
    ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st:ℕ) (p:Parameters) (sel ready:MachineState),
      execute first (6*NLALiteralInputCopy.length n+17+3*st) (initialState n A δ)=some ready ∧ Halted first ready ∧
      execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some sel ∧
      NLARootLiteralFirstSelection.Result n A δ seed p sel ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
      (∀ i,ready.indices (bank 0 i)=sel.indices i) ∧ (ready.indices (bank 0 120190)=0 → 0<ready.indices (bank 0 114013) →
        ∃ (t u m v c a b:ℕ) (f shifted par last:MachineState) (hm:m≤n) (e:Fin m ↪ Fin n),
          let d:=n-m
          let len:=NLALiteralInputCopy.length n
          let ticks:=(6*len+17+3*st+1+t)+1+(3*u+1+(6*words d+21))
          let time:=ticks+1+3*v+1+3*c+1+3*a+1+3*b
          let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
          let o:=assembledOutput hm A sel par e (response 0 len d f) z
          execute (firstReturn first child) ticks (initialState n A δ)=some f ∧ Halted (firstReturn first child) f ∧
          execute (firstShift first child) (ticks+1+3*v) (initialState n A δ)=some shifted ∧ Halted (firstShift first child) shifted ∧
          execute (firstValueMatrix first child) time (initialState n A δ)=some last ∧ Halted (firstValueMatrix first child) last ∧
          t≤6900*(n+1)^3 ∧ (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12) ∧
          v≤19700*(n+1)^3+3 ∧ c≤15*n+14*d+49 ∧ a≤18*d*d+15*d+35 ∧ b≤100*(n+1)^3+24 ∧
          m+sel.indices 114013=n ∧ 0<d ∧ d<n ∧ d^1000≤n^947 ∧ ParentData n m sel par ∧
          Eigensystem (childMatrix n m par) (δ/64) (response 0 len d f) ∧ StrictMono e ∧
          (∀ k:Fin n,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2) ∧
          storedParent n len last-A=o.perturbation ∧ storedValues n len last=o.eigenvalues ∧
          MeasuredOutput hm A δ sel par e (response 0 len d f) z) :=by
  obtain ⟨seed,first,child,K,C,hK,hC,all⟩:=first_shift_spectrum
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
  obtain ⟨c,w,ew,hw,cc,tw,re,im,parentValues,childValues⟩:=private_spectrum len sel f shifted res part e mono cutoff carry tr cursor q
  let wp:=relocateState (firstShift first child).length w
  have composed:=execute_sequence (firstShift first child) (instructions 0 0 writeSpectrum) _ shifted w _ _ ex hx ew
  have done:Halted (firstValue first child) wp:=halted_sequence _ _ _ hw
  have trw:Transport len f wp:=⟨tw.offset,tw.stride,tw.indices,tw.memory⟩
  obtain ⟨a,y,ey,hy,ca,ins,ysafe,yp,yd,block⟩:=write_products_frame n m len hm par f wp ord access trw
  let ypState:=relocateState (firstValue first child).length y
  have afterBlock:=execute_sequence (firstValue first child) (instructions 0 0 NLARootAssemblyShiftWrite.writeTrailing) _ wp y _ _ composed done ey
  have ydone:Halted (firstValueBlock first child) ypState:=halted_sequence _ _ _ hy
  have inputs:MatrixInputs n len par ypState:=⟨ins.offset,ins.stride,ins.size,ins.matrixAddr,ins.room,ins.basis⟩
  obtain ⟨b,last,el,hl,cb,lastPtr,lastSafe,stored⟩:=store_inputs_frame hm A sel par f wp ypState data block inputs
  have full:=execute_sequence (firstValueBlock first child) (instructions 0 0 NLARootAssemblyShiftWrite.conjugate) _ ypState last _ _ afterBlock ydone el
  let dest:=NLARootAssemblySpectrumWrite.base n d ((viewpoint len f).indices 150100)
  have addr:(viewpoint len last).indices 150122+2*(n*n)=dest:=by
    change (viewpoint len last).indices 150122=(viewpoint len y).indices 150100+words ((viewpoint len y).indices 114013)+2*(n*n) at lastPtr
    rw [lastPtr,yp,yd];dsimp [dest,NLARootAssemblySpectrumWrite.base,d];omega
  have keep (j:ℕ) (hj:dest≤j):(viewpoint len last).memory j=(viewpoint len w).memory j:=by
    have low:(viewpoint len f).indices 150100≤dest:=by dsimp [dest,NLARootAssemblySpectrumWrite.base];omega
    exact (lastSafe j (addr ▸ hj)).trans (ysafe j (low.trans hj))
  have read (k:ℕ):readComplex (viewpoint len last).memory dest k=readComplex (viewpoint len w).memory dest k:=
    congrArg₂ Complex.mk (keep _ (by omega)) (keep _ (by omega))
  have vals:storedValues n len last=(assembledOutput hm A sel par e (response 0 len d f) z).eigenvalues:=by
    funext j
    unfold storedValues;rw [addr,read];exact spectrum_in_original_order hm A sel par e _ z _ dest parentValues childValues j
  have phase:Complex.mk (wp.registers (bank 0 8)) (wp.registers (bank 0 13))=z:=congrArg₂ Complex.mk re im
  have mat:=stored e;rw [phase] at mat
  exact ⟨t,u,m,v,c,a,b,f,shifted,par,_,hm,e,ef,hf,ex,hx,full,halted_sequence _ _ _ hl,
    ct,one,cu,cv,cc,ca,cb,part,pos,sm,deg,data,sys,mono,cutoff,mat,vals,flatten_actual hm hn _ _ _ _ e _ _ actual⟩

end NLARootAssemblyGridOrigin
end
