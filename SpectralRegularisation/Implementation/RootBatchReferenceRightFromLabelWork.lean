module

public import SpectralRegularisation.Implementation.RootBatchReferenceColumnLayoutWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalColumnsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootTerminalNominal
  NLABalancedRecoveryStageSequence NLANaturalIndexCode

def situatedProgram (left : Bool) := sequenceProgram (program (columnLayout left))
  (if left then vectorProgram else gatherProgram)

/-- Materialize the original X column selected by the decoded label. The
fixed caller allocates the destination, publishes its pointer for QR and
preserves the prepared rank and bit count. -/
theorem right_from_decoded {n : ℕ} (i:Fin n) (s:MachineState) (pc:s.pc=0)
    (dim:s.indices 178100=n) (label:s.indices 1=i.val)
    (room:s.indices 120002+2*n*n+2*n≤s.indices 31) :
    ∃ t f, execute (situatedProgram false) t s=some f ∧ Halted (situatedProgram false) f ∧
      t≤28*n+47 ∧ f.indices 178120=s.indices 31 ∧ f.indices 178100=n ∧
      f.indices 178101=s.indices 178101 ∧ f.indices 178103=s.indices 178103 ∧
      (∀ j : Fin n, NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=physicalX n s j i) ∧
      (∀ x, x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ r, 129000 ≤ r → f.registers r=s.registers r) := by
  let l:=columnLayout false
  let a:=run l s
  let u : MachineState := {a with pc:=0}
  obtain ⟨dn,sp,tmp,_,wd,out,_,mem,reg,ix⟩:=layout_fields false s
  change u.indices 129000=s.indices 178100 at dn
  change u.indices 129001=s.indices 120002+2*s.indices 1 at sp
  change u.indices 129004=s.indices 178100 at wd
  change u.indices 178120=s.indices 31 at out
  change u.memory=s.memory at mem
  have sameX : u.indices 120002=s.indices 120002:=ix 120002 (Or.inr (Or.inl (by decide)))
  have room' : u.indices 120002+2*i.val+n*(2*n)≤u.indices 178120 := by
    rw [sameX,out]
    have h:=i.isLt
    rw [show n*(2*n)=2*n*n by ring]
    omega
  obtain ⟨v,f,ex,hh,cost,words,memoryFrame,high,real⟩:=pack_right_column i u rfl (dn.trans dim)
    (by rw [sp,label,sameX]) (wd.trans dim) (tmp.trans out.symm) room'
  have prep:=program_correct l s pc
  have hptr: f.indices 178120=s.indices 31:=(high _ (by decide)).trans out
  have common (r:ℕ) (large:171239<r) (ne:r≠178120) : f.indices r=s.indices r:=
    (high r (by omega)).trans (ix r (Or.inr (Or.inr (Or.inr ⟨large,ne⟩))))
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep.1 prep.2.1 ex,halted_sequence _ _ _ hh,
    ?_,hptr,(common _ (by decide) (by decide)).trans dim,common _ (by decide) (by decide),common _ (by decide) (by decide),?_,?_,?_⟩
  · change 13+1+v≤_;omega
  · intro j
    change NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=_
    rw [hptr,←out,words]
    simp only [physicalX,mem,sameX]
  · intro x hx
    exact (memoryFrame x (Or.inl (out ▸ hx))).trans (congrFun mem x)
  · intro r hr
    exact (real r hr).trans (congrFun reg r)

end NLARootBatch.ReferenceTransport
end
