module

public import SpectralRegularisation.Implementation.RootSeedInitializedExecutionWork
public import SpectralRegularisation.Implementation.RootCubicInverseClientWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInverseMachine
open DeterministicSpectralRegularisation
open NLAExternalUniformInverseBackend NLAUniformGramInverseRootSetup NLAUniformGramInverseRuntime
open NLAUniformGramInverseRootProgram NLAUniformGramInverseRoot

theorem words_eq_readMatrix (n base : ℕ) (memory : ℕ → ℝ) :
    NLARootSeedKrylovWordBridge.matrixWords n base memory=
      NLAMatrixMemoryRefinement.readMatrix memory base n :=by
  ext row col
  simp only [NLARootSeedKrylovWordBridge.matrixWords,NLAMonicDivisionMachine.readComplex,
    NLAMatrixMemoryRefinement.readMatrix,NLAMatrixBlockGather.complexWord,Nat.mul_comm]

theorem matrix_below (n base cutoff : ℕ) (s f : MachineState)
    (hbase : base+2*(n*n) ≤ cutoff)
    (hf : ∀addr, addr < cutoff → f.memory addr=s.memory addr) :
    NLARootSeedKrylovWordBridge.matrixWords n base f.memory=
      NLARootSeedKrylovWordBridge.matrixWords n base s.memory :=by
  ext row col
  have hj : row.val*n+col.val < n*n :=by
    simpa only [Nat.mul_comm] using
      NLARootSeedKrylovMachine.flat_index_lt n row.val col.val row.isLt col.isLt
  have h0 : base+2*(row.val*n+col.val) < cutoff :=by omega
  have h1 : base+2*(row.val*n+col.val)+1 < cutoff :=by omega
  simp only [NLARootSeedKrylovWordBridge.matrixWords,NLAMonicDivisionMachine.readComplex,
    hf _ h0,hf _ h1]

theorem inverse_kernel (program : Program) (q R : ℕ) (C : ℝ)
    (hSpec : StandaloneSpec program q R 3 C) (n source out : ℕ)
    (s : MachineState) (hpc : s.pc=0)
    (hN : s.indices 1300=n) (hSource : s.indices 1301=source) (hOut : s.indices 1302=out)
    (hsep : source+2*(n*n) ≤ out)
    (hUnit : IsUnit (NLARootSeedKrylovWordBridge.matrixWords n source s.memory)) :
    ∃ticks f, execute program ticks s=some f ∧ Halted program f ∧
      (ticks:ℝ) ≤ C*((max 1 n:ℕ):ℝ)^(3:ℕ) ∧
      NLARootSeedKrylovWordBridge.matrixWords n out f.memory*
        NLARootSeedKrylovWordBridge.matrixWords n source f.memory=1 ∧
      NLARootSeedKrylovWordBridge.matrixWords n source f.memory*
        NLARootSeedKrylovWordBridge.matrixWords n out f.memory=1 ∧
      (∀addr, addr < out → f.memory addr=s.memory addr) ∧
      (∀addr, (addr < out ∨ out+2*(n*n) ≤ addr) →
        (addr < freshBase n source out ∨ workspaceEnd q R n source out ≤ addr) →
        f.memory addr=s.memory addr) ∧
      (∀i, 1300 ≤ i → f.indices i=s.indices i) ∧
      (∀r, 9 ≤ r → f.registers r=s.registers r) :=by
  have hRead : IsUnit (NLAMatrixMemoryRefinement.readMatrix s.memory source n) :=by
    rw [←words_eq_readMatrix]
    exact hUnit
  obtain ⟨ticks,f,he,hh,hpcf,ht,hLeft,hRight,hm,hi,hr⟩:=
    hSpec n source out s hpc hN hSource hOut hRead
  have hFresh : out+2*n*n ≤ freshBase n source out:=Nat.le_max_right _ _
  have hLower : ∀addr, addr < out → f.memory addr=s.memory addr :=by
    intro addr haddr
    exact hm addr (Or.inl haddr) (Or.inl (by omega))
  have hPreserve:=matrix_below n source out s f hsep hLower
  refine ⟨ticks,f,he,hh,?_,?_,?_,hLower,?_,hi,hr⟩
  · simpa only [Real.rpow_ofNat] using ht
  · rw [hPreserve]
    simpa only [words_eq_readMatrix] using hLeft
  · rw [hPreserve]
    simpa only [words_eq_readMatrix] using hRight
  · simpa only [Nat.mul_assoc] using hm

end NLARootSeedInverseMachine
end
