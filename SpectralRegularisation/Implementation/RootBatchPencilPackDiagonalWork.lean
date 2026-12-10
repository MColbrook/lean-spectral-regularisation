module

public import SpectralRegularisation.Implementation.RootBatchPencilPackPanelsWork
public import SpectralRegularisation.Implementation.RootDiagonalMatrixExecutionWork

@[expose] public section

/-! Decode the three panels copied from the original strided record bank. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem scalar_word (N b i : ℕ) (mem : ℕ→ℝ) :
    NLAPolynomialDegree.readComplex mem (b+offset .weight N) (i*(3*N+1)+0)=(storedTerm N (recordBase N b i) mem).t := by
  apply Complex.ext <;> simp [offset,NLAPolynomialDegree.readComplex,storedTerm,recordBase] <;> congr 1 <;> ring

theorem left_word {N : ℕ} (b i : ℕ) (mem : ℕ→ℝ) (j : Fin N) :
    NLAPolynomialDegree.readComplex mem (b+offset .left N) (i*(3*N+1)+j.val)=(storedTerm N (recordBase N b i) mem).b j := by
  apply Complex.ext <;> simp [offset,NLAPolynomialDegree.readComplex,storedTerm,recordBase] <;> congr 1 <;> ring

theorem right_word {N : ℕ} (b i : ℕ) (mem : ℕ→ℝ) (j : Fin N) :
    NLAPolynomialDegree.readComplex mem (b+offset .right N) (i*(3*N+1)+j.val)=(storedTerm N (recordBase N b i) mem).a j := by
  apply Complex.ext <;> simp [offset,NLAPolynomialDegree.readComplex,storedTerm,recordBase] <;> congr 1 <;> ring

def diagArgs : List NLANaturalIndexCode.Assignment := [
  .literal 131210 0,.add 0 131201 131210,.add 15 131203 131210,.add 16 131204 131210]
def diagCode := NLABalancedRecoveryStageSequence.sequenceProgram (NLANaturalIndexCode.program diagArgs)
  NLARootDiagonalMatrix.diagonalProgram

open NLANaturalIndexCode NLABalancedRecoveryStageSequence

theorem diag_execute (s : MachineState) (pc : s.pc=0) (apart : s.indices 131203+2*h s≤s.indices 131204) :
    ∃ t f,execute diagCode t s=some f ∧ Halted diagCode f ∧ t≤1000*(h s+1)^2+5 ∧
      (fun i j : Fin (h s)=>NLAPolynomialDegree.readComplex f.memory (s.indices 131204) (i.val*h s+j.val))=
        Matrix.diagonal (fun i : Fin (h s)=>NLAPolynomialDegree.readComplex s.memory (s.indices 131203) i.val) ∧
      (∀ z,(z<s.indices 131204 ∨ s.indices 131204+2*h s*h s≤z)→f.memory z=s.memory z) ∧
      (∀ i : ℕ, 46100 ≤ i → i≠131210 → f.indices i=s.indices i) ∧ (∀ i : ℕ, 2 ≤ i → f.registers i=s.registers i) := by
  let m:=run diagArgs s
  let a:={m with pc:=0}
  have idx:=program_correct diagArgs s pc
  have mem : a.memory=s.memory:=run_memory diagArgs s
  have re : a.registers=s.registers:=run_reals diagArgs s
  have inputs : a.indices 0=h s ∧ a.indices 15=s.indices 131203 ∧ a.indices 16=s.indices 131204:=by
    simp [a,m,diagArgs,run,applyAssignment,destination,value,Function.update,h]
  obtain ⟨t,f,ex,hf,ct,out⟩:=NLARootDiagonalMatrix.diagonalProgram_correct (h s) (s.indices 131203)
    (s.indices 131204) a rfl inputs.1 inputs.2.1 inputs.2.2 (Or.inl apart)
  have keep (i : ℕ) (hi : 46100 ≤ i) (ne : i≠131210) : a.indices i=s.indices i :=by
    change (run diagArgs s).indices i=s.indices i
    apply run_index_outside;intro w hw
    have clean : i∉diagArgs.map destination:=by simp [diagArgs,destination];omega
    exact fun eq=>clean (List.mem_map.mpr ⟨w,hw,eq.symm⟩)
  have all:=execute_sequence _ _ s m f 4 t idx.1 idx.2.1 ex
  exact ⟨_,_,all,halted_sequence _ _ _ hf,by omega,by simpa only [relocateState,mem] using out.matrix,
    fun z hz=>(out.outside _ hz).trans (congrFun mem _),fun i hi ne=>(out.indices _ hi).trans (keep _ hi ne),
    fun i hi=>(out.reals _ hi).trans (congrFun re _)⟩

end NLARootBatch.Log.Pack
end
