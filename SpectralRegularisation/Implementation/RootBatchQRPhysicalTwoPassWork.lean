module

public import SpectralRegularisation.Implementation.RootBatchQRPhysicalPassWork
public import SpectralRegularisation.Implementation.RootBatchQRRepeatRouteWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped Matrix.Norms.L2Operator
def qrTwoPass:=sequenceProgram qrPass (sequenceProgram (program qrRepeatArgs) qrPass)
structure QRStoredTwoPass {N j : ℕ} (b : ℕ) (Q : Matrix (Fin N) (Fin j) ℂ) (a f : MachineState) : Prop where
  a1 : ‖qrWords f (f.indices 178153) j-qrMatVec Qᴴ (qrWords a (a.indices 178120) N)‖≤(groupScale b)⁻¹^20
  q1 : ‖qrWords f (f.indices 178155) N-qrMatVec Q (qrWords f (f.indices 178153) j)‖≤(groupScale b)⁻¹^20
  u1 : qrWords f (f.indices 178154) N=qrWords a (a.indices 178120) N-qrWords f (f.indices 178155) N
  a2 : ‖qrWords f (f.indices 178151) j-qrMatVec Qᴴ (qrWords f (f.indices 178154) N)‖≤(groupScale b)⁻¹^20
  q2 : ‖qrWords f (f.indices 178121) N-qrMatVec Q (qrWords f (f.indices 178151) j)‖≤(groupScale b)⁻¹^20
  u2 : qrWords f (f.indices 178152) N=qrWords f (f.indices 178154) N-qrWords f (f.indices 178121) N
  frontier : f.indices 31=f.indices 178152+2*N
  savedFirst : f.indices 178153+2*j≤f.indices 31
  savedSecond : f.indices 178151+2*j≤f.indices 31
  frame : QRTableFrame a f
theorem qr_two_pass {N j b : ℕ} (a : MachineState) (pc : a.pc=0) (Q : Matrix (Fin N) (Fin j) ℂ)
    (pr ad : Bool→ℕ→ℕ→ℝ) (pTable : ∀ i k,groupEntry pr i.val k.val=Q i k) (aTable : ∀ i k,groupEntry ad i.val k.val=Qᴴ i k)
    (pStored : QRTableSource a false N j b pr) (aStored : QRTableSource a true N j b ad)
    (span : a.indices 178120+2*N≤a.indices 31) (amp : ‖qrWords a (a.indices 178120) N‖≤2)
    (cap : ‖Q‖≤2) :
    ∃ t f,execute qrTwoPass t a=some f ∧ Halted qrTwoPass f ∧ t≤52000*(N+1)*(b+1)+36*N+67 ∧ QRStoredTwoPass b Q a f:=by
  obtain ⟨t,g,one,h1,ct,pg⟩:=qr_pass a pc Q pr ad pTable aTable pStored aStored span (amp.trans (by norm_num)) cap
  let c:={g with pc:=0}
  let d:=qrRouteState qrRepeatArgs c
  obtain ⟨st,sh,_⟩:=program_correct qrRepeatArgs c rfl
  obtain ⟨co1,rs1,y1,x2,fr,_⟩:=qr_repeat_ports c
  have dg : QRTableFrame g d:=by
    have p:=qr_repeat_frame c;exact ⟨p.frontier,p.oldmem,p.indices,p.reals⟩
  have frame:=pg.frame.trans dg
  have rptr : d.indices 178120=g.indices 178152:=x2
  have top : d.indices 31=g.indices 31:=fr
  have rspan : d.indices 178120+2*N≤d.indices 31:=by rw [rptr,top,pg.frontier]
  have dinput : qrWords d (d.indices 178120) N=qrWords g (g.indices 178152) N:=by rw [rptr];exact qr_route_words _ _ _ _
  have dnorm : ‖qrWords d (d.indices 178120) N‖≤32:=by rw [dinput];have h:=pg.growth;linarith
  obtain ⟨u,f,two,h2,cu,pf⟩:=qr_pass d rfl Q pr ad pTable aTable (pStored.transport frame) (aStored.transport frame) rspan dnorm cap
  have gf:=dg.trans pf.frame
  have ap : f.indices 178153=g.indices 178151:=(pf.saved _ (by decide)).trans co1
  have rp : f.indices 178154=g.indices 178152:=(pf.saved _ (by decide)).trans rs1
  have yp : f.indices 178155=g.indices 178121:=(pf.saved _ (by decide)).trans y1
  have coef : qrWords f (f.indices 178153) j=qrWords g (g.indices 178151) j:=by rw [ap];exact qr_words_of_prefix _ _ _ pg.coeffSpan gf.oldmem
  have resid : qrWords f (f.indices 178154) N=qrWords g (g.indices 178152) N:=by rw [rp];exact qr_words_of_prefix _ _ _ pg.frontier.ge gf.oldmem
  have prod : qrWords f (f.indices 178155) N=qrWords g (g.indices 178121) N:=by rw [yp];exact qr_words_of_prefix _ _ _ pg.productSpan gf.oldmem
  have boot:=execute_sequence _ _ _ _ _ _ _ st sh two
  have bootH:=halted_sequence (program qrRepeatArgs) qrPass _ h2
  have result : QRStoredTwoPass b Q a f:=by
    constructor
    · rw [coef];exact pg.coeff
    · rw [prod,coef];exact pg.product
    · rw [resid,prod];exact pg.residual
    · rw [resid,←dinput];exact pf.coeff
    · exact pf.product
    · rw [resid,←dinput];exact pf.residual
    · exact pf.frontier
    · rw [ap];exact pg.coeffSpan.trans gf.frontier
    · exact pf.coeffSpan
    · exact frame.trans pf.frame
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ one h1 boot,halted_sequence _ _ _ bootH,?_,?_⟩
  · change t+1+(5+1+u)≤_;rw [show 52000*(N+1)*(b+1)=2*(26000*(N+1)*(b+1)) by ring];omega
  · exact ⟨result.a1,result.q1,result.u1,result.a2,result.q2,result.u2,result.frontier,result.savedFirst,result.savedSecond,
      ⟨result.frame.frontier,result.frame.oldmem,result.frame.indices,result.frame.reals⟩⟩
end NLARootBatch.Packed
end
