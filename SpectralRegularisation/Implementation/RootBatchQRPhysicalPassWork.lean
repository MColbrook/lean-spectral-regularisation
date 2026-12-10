module

public import SpectralRegularisation.Implementation.RootBatchQRCoefficientProductWork
public import SpectralRegularisation.Implementation.RootBatchQRProjectionProductWork
public import SpectralRegularisation.Implementation.RootBatchQRResidualSavedWork
public import SpectralRegularisation.Implementation.RootBatchQRMatrixGrowthWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator
def qrPass:=sequenceProgram qrCoefficientProduct (sequenceProgram qrProjectionProduct qrSubtractResidual)
structure QRPassResult {N j : ℕ} (b : ℕ) (Q : Matrix (Fin N) (Fin j) ℂ) (a f : MachineState) : Prop where
  frontier : f.indices 31=f.indices 178152+2*N
  coeffSpan : f.indices 178151+2*j≤f.indices 31
  productSpan : f.indices 178121+2*N≤f.indices 31
  coeff : ‖qrWords f (f.indices 178151) j-qrMatVec Qᴴ (qrWords a (a.indices 178120) N)‖≤(groupScale b)⁻¹^20
  product : ‖qrWords f (f.indices 178121) N-qrMatVec Q (qrWords f (f.indices 178151) j)‖≤(groupScale b)⁻¹^20
  residual : qrWords f (f.indices 178152) N=qrWords a (a.indices 178120) N-qrWords f (f.indices 178121) N
  growth : ‖qrWords f (f.indices 178152) N‖≤5*‖qrWords a (a.indices 178120) N‖+3
  frame : QRTableFrame a f
  saved : ∀ k,178153≤k → f.indices k=a.indices k
theorem qr_pass {N j b : ℕ} (a : MachineState) (pc : a.pc=0) (Q : Matrix (Fin N) (Fin j) ℂ)
    (pr ad : Bool→ℕ→ℕ→ℝ) (pTable : ∀ i k,groupEntry pr i.val k.val=Q i k) (aTable : ∀ i k,groupEntry ad i.val k.val=Qᴴ i k)
    (pStored : QRTableSource a false N j b pr) (aStored : QRTableSource a true N j b ad)
    (span : a.indices 178120+2*N≤a.indices 31) (amp : ‖qrWords a (a.indices 178120) N‖≤32)
    (cap : ‖Q‖≤2) :
    ∃ t f,execute qrPass t a=some f ∧ Halted qrPass f ∧ t≤26000*(N+1)*(b+1)+18*N+30 ∧ QRPassResult b Q a f:=by
  let x:=qrWords a (a.indices 178120) N
  obtain ⟨t,g,p1,hh1,ct1,xptr,aend,ae,fg,save1⟩:=qr_coefficient_product a pc ad Qᴴ aTable aStored span (amp.trans (by norm_num))
  let c:={g with pc:=0}
  let coef:=qrWords c (c.indices 178121) j
  have ae' : ‖coef-qrMatVec Qᴴ x‖≤(groupScale b)⁻¹^20:=ae
  have capA : ‖Qᴴ‖≤2:=by rw [Matrix.l2_opNorm_conjTranspose];exact cap
  have coNorm : ‖coef‖≤2*‖x‖+1:=qr_matrix_growth Qᴴ capA b x coef ae'
  have co256 : ‖coef‖≤256:=by change ‖x‖≤32 at amp;linarith
  have cg : QRTableFrame a c:=⟨fg.frontier,fg.oldmem,fg.indices,fg.reals⟩
  have csp : c.indices 178121+2*j≤c.indices 31:=aend.ge
  obtain ⟨u,h,p2,hh2,ct2,hsave,hcoef,hend,pe,fh,save2⟩:=qr_projection_product c rfl pr Q pTable (pStored.transport cg) csp co256
  let d:={h with pc:=0}
  have dh : QRTableFrame c d:=⟨fh.frontier,fh.oldmem,fh.indices,fh.reals⟩
  have dh0 : QRTableFrame a d:=cg.trans dh
  have dim : d.indices 178100=N:=(dh0.indices _ (by decide) (by decide) (by decide) (by decide)).trans pStored.dim
  have xa : d.indices 178150=a.indices 178120:=hsave.trans xptr
  have sb : d.indices 178150+2*N≤d.indices 31:=by rw [xa];exact span.trans dh0.frontier
  have sy : d.indices 178121+2*N≤d.indices 31:=hend.ge
  have coSpan : d.indices 178151+2*j≤d.indices 31:=by change h.indices 178151+2*j≤_;rw [hcoef];exact csp.trans dh.frontier
  have coDH : qrWords d (d.indices 178151) j=coef:=by 
    change qrWords d (h.indices 178151) j=_;rw [hcoef];exact qr_words_of_prefix _ _ _ csp dh.oldmem
  let product:=qrWords d (d.indices 178121) N
  have pe' : ‖product-qrMatVec Q coef‖≤(groupScale b)⁻¹^20:=pe
  have prodNorm:=qr_matrix_growth Q cap b coef product pe'
  obtain ⟨v,f,sub,hh3,ct3,rbase,rend,subval,df,acoef,save3⟩:=qr_subtract_residual d rfl N dim sb sy
  have pred : f.indices 178121=d.indices 178121:=qr_subtract_saved_index sub _ (by decide) (by decide)
  have fprod : qrWords f (f.indices 178121) N=product:=by rw [pred];exact qr_words_of_prefix _ _ _ sy df.oldmem
  have fcoef : qrWords f (f.indices 178151) j=coef:=by rw [acoef];exact (qr_words_of_prefix _ _ _ coSpan df.oldmem).trans coDH
  have original : qrWords d (d.indices 178150) N=x:=by rw [xa];exact qr_words_of_prefix _ _ _ span dh0.oldmem
  have rvalue : qrWords f (f.indices 178152) N=x-product:=by rw [subval,original]
  have inner:=execute_sequence _ _ _ _ _ _ _ p2 hh2 sub
  have innerH:=halted_sequence qrProjectionProduct qrSubtractResidual _ hh3
  have frame:=dh0.trans df
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ p1 hh1 inner,halted_sequence _ _ _ innerH,?_,?_⟩
  · change t+1+(u+1+v)≤_;rw [show 26000*(N+1)*(b+1)=2*(13000*(N+1)*(b+1)) by ring];omega
  · constructor
    · exact rend
    · change f.indices 178151+2*j≤_;rw [acoef];exact coSpan.trans df.frontier
    · change f.indices 178121+2*N≤_;rw [pred];exact sy.trans df.frontier
    · change ‖qrWords f (f.indices 178151) j-qrMatVec Qᴴ x‖≤_;rw [fcoef];exact ae'
    · change ‖qrWords f (f.indices 178121) N-qrMatVec Q (qrWords f (f.indices 178151) j)‖≤_;rw [fcoef,fprod];exact pe'
    · change qrWords f (f.indices 178152) N=x-qrWords f (f.indices 178121) N;rw [fprod];exact rvalue
    · change ‖qrWords f (f.indices 178152) N‖≤_;rw [rvalue];have tr:=norm_sub_le x product;change _≤5*‖x‖+3;linarith
    · exact ⟨frame.frontier,frame.oldmem,frame.indices,frame.reals⟩
    · intro k hk;exact (save3 k hk).trans ((save2 k hk).trans (save1 k hk))
end NLARootBatch.Packed
end
