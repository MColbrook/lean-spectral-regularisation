module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCofactorCopyWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAPolynomialDegree

def copyDecodedRow (left : Bool) : Program := sequenceProgram (program (numeratorLayout left))
  (sequenceProgram (selectNumeratorScale left) scaledNumeratorCopy)

/-- Copy the decoded original row into its contiguous destination. The
adjoint-left numerator multiplies the original S row by the physical
dyadic ceiling, with no conjugation of S. -/
theorem copy_decoded_row (left : Bool) (a : MachineState) (pc : a.pc=0)
    (sep : a.indices (rowSourcePort left)+2*(a.indices 1*a.indices (rowWidthPort left))+
      2*a.indices (rowWidthPort left)≤a.indices 181214) :
    let w:=a.indices (rowWidthPort left)
    let src:=a.indices (rowSourcePort left)+2*(a.indices 1*w)
    let dst:=a.indices 181214
    let α:ℝ:=if left then a.registers 171207 else 1
    ∃ t f, execute (copyDecodedRow left) t a=some f ∧ Halted (copyDecodedRow left) f ∧
      t≤23*w+39 ∧
      (∀ j, j<w → NLAPolynomialDegree.readComplex f.memory dst j=(α:ℂ)*NLAPolynomialDegree.readComplex a.memory src j) ∧
      (∀ x, x<dst ∨ dst+2*w≤x → f.memory x=a.memory x) ∧
      (∀ (k : ℕ), 33504 ≤ k → k≠181215 → k≠181216 → k≠181217 → f.indices k=a.indices k) ∧
      (∀ (k : ℕ), 10 ≤ k → k≠171207 → f.registers k=a.registers k) := by
  intro w src dst α
  let prep:=run (numeratorLayout left) a
  obtain ⟨width,input,output,mem,real,ports⟩:=numerator_layout left a
  have setup:=program_correct (numeratorLayout left) a pc
  let h:MachineState:={prep with pc:=0}
  obtain ⟨u,g,eg,hg,ug,factor,gi,gm,gr⟩:=select_numerator_scale left h rfl
  let e:MachineState:={g with pc:=0}
  have len : e.indices 0=w := (congrFun gi 0).trans width
  have srcWord : e.indices 15=src := (congrFun gi 15).trans input
  have dstWord : e.indices 16=dst := (congrFun gi 16).trans output
  obtain ⟨v,b,eb,hb,vg,words,frame,ix,rr⟩:=copy_numerator_row e rfl w src dst len srcWord dstWord sep
  have fac : e.registers 171207=α := by
    change g.registers 171207=_
    rw [factor];change (if left then prep.registers 171207 else 1)=_
    rw [show prep.registers=a.registers from real]
  have mf : e.memory=a.memory:=gm.trans mem
  have tail:=execute_sequence _ _ _ _ _ _ _ eg hg eb
  have stop:=halted_sequence (selectNumeratorScale left) _ _ hb
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ setup.1 setup.2.1 tail,halted_sequence _ _ _ stop,?_,?_,?_,?_,?_⟩
  · change (numeratorLayout left).length+1+(u+1+v)≤_
    have sz : (numeratorLayout left).length=7:=rfl
    omega
  · intro j hj
    change NLAPolynomialDegree.readComplex b.memory dst j=_
    simpa only [fac,mf] using words j hj
  · intro x hx; exact (frame x hx).trans (congrFun mf x)
  · intro k large x y z
    exact (ix k large).trans ((congrFun gi k).trans (ports k (by omega) x y z))
  · intro k large ne
    exact (rr k large).trans ((gr k ne).trans (congrFun real k))
end NLARootBatch.ReferenceTransport
end
