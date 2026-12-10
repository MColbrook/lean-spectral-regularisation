module

public import SpectralRegularisation.Implementation.RootBatchReferenceCandidateBitControlWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTargetStreamFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceWriteInactiveTermsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceIndexBranchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver

def maskedTargetTerms (side:Bool):Program:=IndexTest.code 191408 191409 (streamSavedTaylor side true) writeInactiveTerms
def maskIxKept (q:ℕ):Prop:=q∉[190479,132853,132854,181231,184205,190450,190455,190456,190457,190458] ∧ q∉termIndexChanges
def maskReKept (q:ℕ):Prop:=q∉termRealChanges ∧ q∉[190401,190402,190403,190404,190410,190411,190415,190416,190417,190418,190419,190420]
instance(q:ℕ):Decidable (maskIxKept q):=inferInstanceAs (Decidable (_ ∧ _))
instance(q:ℕ):Decidable (maskReKept q):=inferInstanceAs (Decidable (_ ∧ _))

theorem masked_target_terms {n r k T h s:ℕ} (side:Bool) (x:Fin k→ℂ) (c:Fin r→ℂ)
    (z:ℂ) (tgt:Fin n) (col:Fin r) (I:GridKey) (a:MachineState) (pc:a.pc=0) (amount:a.indices 180012=s)
    (zero:a.indices 191408=0) (binary:a.indices 191409=0 ∨ a.indices 191409=1)
    (bit:a.indices 191409=1 ↔ I∈acceptedKeys x (if side then star z else z) T h)
    (pos:a.indices 190453=tgt.val) (column:a.indices 190451=col.val) (dim:a.indices 180000=n)
    (pole:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z)
    (entry:NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (col.val*n+tgt.val)=c col)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h):
    ∃ t f,execute (maskedTargetTerms side) t a=some f ∧ Halted (maskedTargetTerms side) f ∧ t≤14*s+53 ∧
      (∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (a.indices 190405) e=
        if I∈acceptedKeys x (if side then star z else z) T h then cellCoefficient c (if side then star z else z) h I col e else 0) ∧
      (∀ y,y<a.indices 190405 ∨ a.indices 190405+2*s≤y → f.memory y=a.memory y) ∧
      (∀ q,maskIxKept q → f.indices q=a.indices q) ∧ ∀ q,maskReKept q → f.registers q=a.registers q:=by
  classical
  let e:={a with pc:=0}
  rcases binary with off|on
  · have absent:I∉acceptedKeys x (if side then star z else z) T h:=by intro yes;have hit:=bit.mpr yes;omega
    obtain ⟨u,f,clear,hf,cp,words,mem,fi,fr⟩:=write_inactive_terms s e rfl amount
    obtain ⟨go,stop⟩:=IndexTest.take_false 191408 191409 (streamSavedTaylor side true) writeInactiveTerms a f u pc (by omega) clear hf
    exact ⟨_,_,go,stop,by omega,by intro j fit;simpa only [e,relocateState,if_neg absent] using words j fit,mem,
      fun q keep=>fi q keep.2,fun q keep=>fr q keep.1⟩
  · have active:=bit.mp on
    have far:=accepted_cell_far x (if side then star z else z) I active
    obtain ⟨u,f,stream,hf,cp,words,mem,fi,fr⟩:=stream_saved_target_frame side c z tgt col h s I e rfl pos column dim pole entry amount center width far
    obtain ⟨go,stop⟩:=IndexTest.take_true 191408 191409 (streamSavedTaylor side true) writeInactiveTerms a f u pc (by omega) stream hf
    exact ⟨_,_,go,stop,by omega,by intro j fit;simpa only [e,relocateState,if_pos active] using words j fit,mem,
      fun q keep=>fi q keep.1 keep.2,fun q keep=>fr q keep.1 keep.2⟩
end NLARootBatch.MomentGeometry
end
