module

public import SpectralRegularisation.Implementation.RootBatchReferenceMaskedTargetTermsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def paddedTargetTerms(side:Bool):Program:=IndexTest.code 190451 (savedLowRank side) (maskedTargetTerms side) writeInactiveTerms

def paddedCoefficient {r k:ℕ} (x:Fin k→ℂ) (c:Fin r→ℂ) (z:ℂ) (T h:ℕ) (I:GridKey) (col e:ℕ):ℂ:=
  if fit:col<r then if I∈acceptedKeys x z T h then cellCoefficient c z h I ⟨col,fit⟩ e else 0 else 0

theorem padded_target_terms {n r k T h s:ℕ} (side:Bool) (x:Fin k→ℂ) (c:Fin r→ℂ) (z:ℂ) (tgt:Fin n)
    (col:ℕ) (I:GridKey) (a:MachineState) (pc:a.pc=0) (trm:a.indices 180012=s) (rank:a.indices (savedLowRank side)=r)
    (zero:a.indices 191408=0) (binary:a.indices 191409=0 ∨ a.indices 191409=1)
    (bit:a.indices 191409=1 ↔ I∈acceptedKeys x (if side then star z else z) T h)
    (pos:a.indices 190453=tgt.val) (column:a.indices 190451=col) (dim:a.indices 180000=n)
    (pole:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z)
    (entry:∀ cf:col<r,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (col*n+tgt.val)=c ⟨col,cf⟩)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h):
    ∃ t f,execute (paddedTargetTerms side) t a=some f ∧ Halted (paddedTargetTerms side) f ∧ t≤14*s+56 ∧
      (∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (a.indices 190405) e=
        paddedCoefficient x c (if side then star z else z) T h I col e) ∧
      (∀ y,y<a.indices 190405 ∨ a.indices 190405+2*s≤y → f.memory y=a.memory y) ∧
      (∀ q,maskIxKept q → f.indices q=a.indices q) ∧ ∀ q,maskReKept q → f.registers q=a.registers q:=by
  classical
  let e:={a with pc:=0}
  by_cases valid:col<r
  · let cc:Fin r:=⟨col,valid⟩
    obtain ⟨u,f,go,hf,cap,data,frame,fi,fr⟩:=masked_target_terms side x c z tgt cc I e rfl trm zero binary bit pos column dim pole (entry valid) center width
    obtain ⟨run,halt⟩:=IndexTest.take_true 190451 (savedLowRank side) (maskedTargetTerms side) writeInactiveTerms a f u pc
      (by rw [column,rank];exact valid) go hf
    exact ⟨_,_,run,halt,by omega,by intro j fit;simpa only [paddedCoefficient,dif_pos valid,cc,e,relocateState] using data j fit,frame,fi,fr⟩
  · obtain ⟨u,f,go,hf,cap,data,frame,fi,fr⟩:=write_inactive_terms s e rfl trm
    obtain ⟨run,halt⟩:=IndexTest.take_false 190451 (savedLowRank side) (maskedTargetTerms side) writeInactiveTerms a f u pc
      (by rw [column,rank];omega) go hf
    exact ⟨_,_,run,halt,by omega,by intro j fit;simpa only [paddedCoefficient,dif_neg valid,e,relocateState] using data j fit,frame,
      fun q g=>fi q g.2,fun q g=>fr q g.1⟩
end NLARootBatch.MomentGeometry
end
