module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateComputedBasesWork
public import SpectralRegularisation.Implementation.RootAssemblyFinalMatrixAndFieldsWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralJointBoundsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace NLARootAssemblyGridOrigin
open NLARootAssemblyChildReceiver Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn
  NLARootAssemblyPublicError NLAMatrixMemoryRefinement NLARootAssemblyShiftWrite NLARootLiteralFirstSelection NLARootAssemblyFirstStop
  NLABalancedRecoveryStageSequence NLARootAssemblyBasisWrite NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def firstFullReturn (first child:Program):=sequenceProgram (firstBases first child)
  (sequenceProgram (instructions 0 0 (protectShift gatherAndStore)) finishParentMatrix)

/-- Compose two ordinal suffixes and the four public writes on the same
state. Only the instruction pointer moves when a completed state is
relocated into a sequential program. -/
theorem publish_after_suffixes (pre mid post:Program) (n:ℕ) (A:CMatrix n) (δ:ℝ)
    (u v w:ℕ) (before between after:MachineState)
    (ep:execute pre u (initialState n A δ)=some before) (hp:Halted pre before)
    (em:execute mid v {before with pc:=0}=some between) (hm:Halted mid between)
    (es:execute post w {between with pc:=0}=some after) (hs:Halted post after):
    let a:=NLALiteralInputCopy.length n
    let prog:=publishAll (sequenceProgram pre (sequenceProgram mid post))
    ∃ (copy pack:ℕ) (final:MachineState),execute prog (copy+1+2*(u+1+(v+1+w))+1+pack+1+(6*(2*n+4*(n*n))+16)) (initialState n A δ)=some final ∧
      Halted prog final ∧ copy≤6*a+17 ∧ pack≤16*(n*n)+11 ∧
      (decodeOutput n final.memory).perturbation=storedParent n a after-A ∧
      (decodeOutput n final.memory).eigenvalues=storedValues n a after ∧
      (decodeOutput n final.memory).eigenbasis=storedBasisAt (2*n) n a after ∧
      (decodeOutput n final.memory).inverseEigenbasis=storedBasisAt (2*n+2*(n*n)) n a after:=by
  intro a prog
  have tail:=execute_sequence mid post {before with pc:=0} between after v w em hm es
  have hh:=halted_sequence mid post after hs
  have full:=execute_sequence pre (sequenceProgram mid post) _ before _ u _ ep hp tail
  have finish:=halted_sequence pre (sequenceProgram mid post) _ hh
  obtain ⟨c,p,f,ex,hf,b,d,e,x,y,z⟩:=publish_all _ n A δ _ _ full finish
  exact ⟨c,p,f,ex,hf,b,d,e,x,y,z⟩

/-- All four public output fields of the actual original first nonterminal
positive-dimensional return. The recursive child, its measured tolerance,
and the parent's measured conditioning recurrence are the same witnesses
through the final decode. -/
theorem first_public_four_fields :
    ∃ (seed first child:Program) (K C:ℝ),0<K ∧ 0<C ∧
    ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (st:ℕ) (p:Parameters) (sel ready:MachineState),
      execute first (6*NLALiteralInputCopy.length n+17+3*st) (initialState n A δ)=some ready ∧ Halted first ready ∧
      execute (NLARootLiteralFirstSelection.program seed) st (initialState n A δ)=some sel ∧
      NLARootLiteralFirstSelection.Result n A δ seed p sel ∧ (st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
      (∀ i,ready.indices (bank 0 i)=sel.indices i) ∧
      (ready.indices (bank 0 120190)=0 → 0<ready.indices (bank 0 114013) →
        ∃ (t u m v c h k ta tb copy pack:ℕ) (old shifted par final:MachineState) (hm:m≤n) (e:Fin m ↪ Fin n),
          let d:=n-m
          let a:=NLALiteralInputCopy.length n
          let ticks:=(6*a+17+3*st+1+t)+1+(3*u+1+(6*words d+21))
          let prefixTime:=ticks+1+3*v+1+3*c+1+3*h
          let total:=prefixTime+1+(3*k+1+(3*ta+1+3*tb))
          let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
          let o:=assembledOutput hm A sel par e (response 0 a d old) z
          execute (firstReturn first child) ticks (initialState n A δ)=some old ∧ Halted (firstReturn first child) old ∧
          execute (firstShift first child) (ticks+1+3*v) (initialState n A δ)=some shifted ∧ Halted (firstShift first child) shifted ∧
          execute (publishAll (firstFullReturn first child)) (copy+1+2*total+1+pack+1+(6*(2*n+4*(n*n))+16)) (initialState n A δ)=some final ∧
          Halted (publishAll (firstFullReturn first child)) final ∧
          (decodeOutput n final.memory).perturbation=o.perturbation ∧ (decodeOutput n final.memory).eigenvalues=o.eigenvalues ∧
          (decodeOutput n final.memory).eigenbasis=o.eigenbasis ∧ (decodeOutput n final.memory).inverseEigenbasis=o.inverseEigenbasis ∧
          t≤6900*(n+1)^3 ∧ (d=1 → u=17) ∧ (2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12) ∧
          v≤19700*(n+1)^3+3 ∧ c≤15*n+14*d+49 ∧ h≤100*(n+1)^3+32 ∧ k≤3200*(n+1)^3+1406 ∧
          ta≤18*d*d+15*d+35 ∧ tb≤100*(n+1)^3+24 ∧ copy≤6*a+17 ∧ pack≤16*(n*n)+11 ∧
          m+sel.indices 114013=n ∧ 0<d ∧ d<n ∧ d^1000≤n^947 ∧ ParentData n m sel par ∧
          Eigensystem (childMatrix n m par) (δ/64) (response 0 a d old) ∧ StrictMono e ∧
          (∀ i:Fin n,(∃ j,e j=i) ↔ scoreWord sel i≤(sel.registers 114001)^2) ∧
          MeasuredOutput hm A δ sel par e (response 0 a d old) z ∧ MeasuredFactors hm A δ sel par e (response 0 a d old) z):=by
  obtain ⟨seed,first,child,K,C,hK,hC,all⟩:=first_basis_joint_bounds
  refine ⟨seed,first,child,K,C,hK,hC,?_⟩
  intro n A δ hn hA hd hu
  obtain ⟨st,p,sel,g,eg,hg,es,res,clock,source,run⟩:=all n A δ hn hA hd hu
  refine ⟨st,p,sel,g,eg,hg,es,res,clock,source,?_⟩
  intro flag bad
  obtain ⟨t,u,m,v,c,h,old,shifted,par,wp,last,hm,e,ef,hf,ex,hx,composed,done,eb,hb,ct,one,cu,cv,cc,cb,
    part,pos,sm,deg,parent,sys,mono,cutoff,original,ord,access,cursor,rePrev,imPrev,tr,yp,zp,ym,zm,ev,measured,factors⟩:=run flag bad
  let a:=NLALiteralInputCopy.length n
  let d:=n-m
  let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
  obtain ⟨k,solved,eo,ho,ck,transport,phaseRe,phaseIm,vals,right,left⟩:=compute_private_bases hm (by omega) a A
    sel par old last δ e mono cutoff access tr cursor original yp zp ym zm z measured ev
  have phase:(⟨solved.registers (bank 0 8),solved.registers (bank 0 13)⟩:ℂ)=z:=
    congrArg₂ Complex.mk (phaseRe.trans rePrev) (phaseIm.trans imPrev)
  obtain ⟨ta,tb,f,ey,hy,ca,cm,mat,sp,rt,lt⟩:=finish_parent_fields hm a A sel par old solved e z parent ord access transport phase vals right left
  obtain ⟨copy,pack,published,ep,hp,co,cp,pe,pv,px,pw⟩:=publish_after_suffixes (firstBases first child)
    (instructions 0 0 (protectShift gatherAndStore)) finishParentMatrix n A δ _ _ _ last solved f eb hb eo ho ey hy
  let o:=assembledOutput hm A sel par e (response 0 a d old) z
  have p1:(decodeOutput n published.memory).perturbation=o.perturbation:=pe.trans mat
  have p2:(decodeOutput n published.memory).eigenvalues=o.eigenvalues:=pv.trans sp
  have p3:(decodeOutput n published.memory).eigenbasis=o.eigenbasis:=px.trans rt
  have p4:(decodeOutput n published.memory).inverseEigenbasis=o.inverseEigenbasis:=pw.trans lt
  refine ⟨t,u,m,v,c,h,k,ta,tb,copy,pack,old,shifted,par,published,hm,e,?_⟩
  exact ⟨ef,hf,ex,hx,ep,hp,
    p1,p2,p3,p4,ct,one,cu,cv,cc,cb,ck,ca,cm,co,cp,part,pos,sm,deg,parent,sys,mono,cutoff,measured,factors⟩

end NLARootAssemblyGridOrigin
end
