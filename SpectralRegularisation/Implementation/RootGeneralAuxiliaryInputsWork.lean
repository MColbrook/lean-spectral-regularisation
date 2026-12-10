module

public import SpectralRegularisation.Implementation.FFTClientCauchyDenseCanonicalDataWork
public import SpectralRegularisation.Implementation.IdentityPaddingProgramWork
public import SpectralRegularisation.Implementation.SourceAuxiliaryNodeValuesWork
public import SpectralRegularisation.Implementation.SourceAuxiliaryNodeLoopWork

@[expose] public section

/-! Building blocks for the real auxiliary nodes and for applying the Cauchy
operator to the identity. The padding program uses an empty leading block,
so there is no preexisting identity matrix to supply. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryInputs
open Matrix DeterministicSpectralRegularisation NLAIdentityPaddingRefinement
  NLAMatrixMemoryRefinement NLAAuxiliaryCauchyNodes

theorem empty_padding (n : ℕ) (A : CMatrix 0) : paddedIdentity 0 n (Nat.zero_le n) A=1 := by
  have ha : A=1 := Subsingleton.elim _ _
  rw [ha,paddedIdentity,Matrix.fromBlocks_one]
  apply Matrix.ext
  intro i j
  simp [Matrix.submatrix,Matrix.one_apply]

theorem identity_stage (n dest : ℕ) (a : MachineState) (pc : a.pc=0)
    (zero : a.indices 1100=0) (order : a.indices 1101=n)
    (src : a.indices 1102=dest) (dst : a.indices 1103=dest) :
    ∃ ticks f,execute NLAIdentityPaddingProgram.paddingProgram ticks a=some f ∧
      Halted NLAIdentityPaddingProgram.paddingProgram f ∧ ticks ≤ 100*(n*n+1) ∧
      NLAMatrixMemoryRefinement.readMatrix f.memory dest n=1 ∧
      (∀ x,x<dest ∨ dest+4*n*n ≤ x → f.memory x=a.memory x) ∧
      (∀ i,1024 ≤ i → f.indices i=a.indices i) ∧
      (∀ i,9 ≤ i → f.registers i=a.registers i) := by
  obtain ⟨ticks,f,he,hh,_,ht,hw,hm,hi,hr⟩:=NLAIdentityPaddingProgram.paddingProgram_correct
    0 n dest dest (Nat.zero_le n) a pc zero order src dst (by simp)
  exact ⟨ticks,f,he,hh,ht,hw.trans (empty_padding n _),hm,hi,hr⟩

theorem node_stage (n dest : ℕ) (offset : ℝ) (a : MachineState) (pc : a.pc=0)
    (order : a.indices 0=n) (off : a.registers 8=offset) (dst : a.indices 17=dest) :
    ∃ ticks f,execute NLASourceAuxiliaryNodeProgram.nodeProgram ticks a=some f ∧
      Halted NLASourceAuxiliaryNodeProgram.nodeProgram f ∧ ticks ≤ 9*n+5 ∧
      (∀ j : Fin n,NLAPolynomialDegree.readComplex f.memory dest j.val=shiftedNodes offset j) ∧
      (∀ x,x<dest ∨ dest+2*n ≤ x → f.memory x=a.memory x) ∧
      (∀ i,18 ≤ i → f.indices i=a.indices i) ∧ (∀ i,8 ≤ i → f.registers i=a.registers i) := by
  obtain ⟨ticks,f,he,hh,_,ht,hw,hm,_,hi,hr⟩:=NLASourceAuxiliaryNodeLoop.nodeProgram_correct
    n dest offset a pc order off dst
  refine ⟨ticks,f,he,hh,ht,?_,hm,hi,hr⟩
  intro j
  apply Complex.ext
  · exact (hw j.val j.isLt).1
  · exact (hw j.val j.isLt).2

end NLARootGeneralAuxiliaryInputs
end
