module

public import SpectralRegularisation.Implementation.RootBatchReferenceRightFromLabelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootTerminalNominal
  NLABalancedRecoveryStageSequence NLANaturalIndexCode

/-- The adjoint-left physical layout and complete gather, conjugation and
division use the original decoded W row. -/
theorem left_from_factor {n : ℕ} (i:Fin n) (s:MachineState) (pc:s.pc=0)
    (dim:s.indices 178100=n) (label:s.indices 1=i.val)
    (factor:ℝ) (positive:0<factor) (scale:2*s.registers 129001=factor)
    (room:s.indices 120003+2*n*n≤s.indices 31) :
    ∃ t f, execute (situatedProgram true) t s=some f ∧ Halted (situatedProgram true) f ∧
      t≤83*n+71 ∧ f.indices 178120=s.indices 31+2*n ∧ f.indices 178100=n ∧
      f.indices 178101=s.indices 178101 ∧ f.indices 178103=s.indices 178103 ∧
      (∀ j : Fin n, NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=star (physicalW n s i j)/(factor:ℂ)) ∧
      (∀ x, x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ r, 129000 ≤ r → f.registers r=s.registers r) := by
  let l:=columnLayout true
  let a:=run l s
  let u : MachineState := {a with pc:=0}
  obtain ⟨dn,sp,tmp,output,wd,out,_,mem,reg,ix⟩:=layout_fields true s
  change u.indices 129000=s.indices 178100 at dn
  change u.indices 129001=s.indices 120003+2*(s.indices 1*s.indices 178100) at sp
  change u.indices 129004=1 at wd
  change u.indices 178120=s.indices 31+2*s.indices 178100 at out
  change u.indices 129002=s.indices 31 at tmp
  change u.memory=s.memory at mem
  rw [dim] at out
  have sameW : u.indices 120003=s.indices 120003:=ix 120003 (Or.inr (Or.inl (by decide)))
  have room' : u.indices 120003+2*(i.val*n)+2*n≤u.indices 129002 := by
    rw [sameW,tmp]
    have cut : (i.val+1)*n≤n*n:=Nat.mul_le_mul_right n i.isLt
    rw [Nat.add_mul,one_mul] at cut
    rw [show 2*n*n=2*(n*n) by ring] at room
    omega
  have os : u.indices 129003=u.indices 178120:=by
    change u.indices 129003=s.indices 31+2*s.indices 178100 at output
    rw [output,out,dim]
  obtain ⟨v,f,ex,hh,cost,words,memoryFrame,high,real⟩:=pack_left_column i u rfl factor positive
    (by change 2*a.registers 129001=factor;rw [show a.registers=s.registers from reg];exact scale)
    (dn.trans dim) (by rw [sp,sameW,dim,label]) wd os room' (by rw [tmp,out])
  have prep:=program_correct l s pc
  have hptr : f.indices 178120=s.indices 31+2*n:=(high _ (by decide)).trans out
  have common (r:ℕ) (large:171239<r) (ne:r≠178120) : f.indices r=s.indices r:=
    (high r (by omega)).trans (ix r (Or.inr (Or.inr (Or.inr ⟨large,ne⟩))))
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep.1 prep.2.1 ex,halted_sequence _ _ _ hh,
    ?_,hptr,(common _ (by decide) (by decide)).trans dim,common _ (by decide) (by decide),common _ (by decide) (by decide),?_,?_,?_⟩
  · change 13+1+v≤_;omega
  · intro j
    change NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=_
    rw [hptr,←out,words]
    simp only [physicalW,mem,sameW]
  · intro x hx
    exact (memoryFrame x (Or.inl (tmp ▸ hx)) (Or.inl (by rw [out];omega))).trans (congrFun mem x)
  · intro r hr
    exact (real r hr).trans (congrFun reg r)

end NLARootBatch.ReferenceTransport
end
