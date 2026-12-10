module

public import SpectralRegularisation.Implementation.RootBatchPencilPackDiagonalWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorTransposeWork

@[expose] public section

/-! Copies from the record bank expose the actual weight and two vector
words, without a supplied packed-panel hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem weight_execute (s : MachineState) (pc : s.pc=0)
    (apart : base s+offset .weight (n s)+h s*(2*(3*n s+1))≤addr .weight s) :
    ∃ t f,execute (panelCode .weight) t s=some f ∧ Halted (panelCode .weight) f ∧
      t≤h s*(12*sz .weight (n s)+16)+39 ∧
      (∀ i : Fin (h s),NLAPolynomialDegree.readComplex f.memory (addr .weight s) i.val=(storedTerm (n s) (recordBase (n s) (base s) i.val) s.memory).t) ∧
      (∀ z,(z<addr .weight s ∨ addr .weight s+h s*(2*sz .weight (n s))≤z)→f.memory z=s.memory z) ∧
      (∀ i : ℕ, 13300 ≤ i → (i<131210 ∨ 131215 < i) → f.indices i=s.indices i) ∧
      (∀ i : ℕ, 32 ≤ i → f.registers i=s.registers i) := by
  obtain ⟨t,f,ex,hf,ct,cp,fr,ix,re⟩:=panel_execute .weight s pc apart
  refine ⟨t,f,ex,hf,ct,?_,fr,ix,re⟩
  intro i
  simpa only [sz,Nat.mul_one,Nat.add_zero,Fin.val_zero] using ((cp i ⟨0,by simp [sz]⟩).trans (scalar_word (n s) (base s) i.val s.memory))

theorem left_execute (s : MachineState) (pc : s.pc=0)
    (apart : base s+offset .left (n s)+h s*(2*(3*n s+1))≤addr .left s) :
    ∃ t f,execute (panelCode .left) t s=some f ∧ Halted (panelCode .left) f ∧
      t≤h s*(12*sz .left (n s)+16)+39 ∧
      (∀ i : Fin (h s),∀ j : Fin (n s),NLAPolynomialDegree.readComplex f.memory (addr .left s) (i.val*n s+j.val)=(storedTerm (n s) (recordBase (n s) (base s) i.val) s.memory).b j) ∧
      (∀ z,(z<addr .left s ∨ addr .left s+h s*(2*sz .left (n s))≤z)→f.memory z=s.memory z) ∧
      (∀ i : ℕ, 13300 ≤ i → (i<131210 ∨ 131215 < i) → f.indices i=s.indices i) ∧
      (∀ i : ℕ, 32 ≤ i → f.registers i=s.registers i) := by
  obtain ⟨t,f,ex,hf,ct,cp,fr,ix,re⟩:=panel_execute .left s pc apart
  refine ⟨t,f,ex,hf,ct,?_,fr,ix,re⟩
  intro i j
  exact (cp i j).trans (left_word (base s) i.val s.memory j)

theorem right_execute (s : MachineState) (pc : s.pc=0)
    (apart : base s+offset .right (n s)+h s*(2*(3*n s+1))≤addr .right s) :
    ∃ t f,execute (panelCode .right) t s=some f ∧ Halted (panelCode .right) f ∧
      t≤h s*(12*sz .right (n s)+16)+39 ∧
      (∀ i : Fin (h s),∀ j : Fin (n s),NLAPolynomialDegree.readComplex f.memory (addr .right s) (i.val*n s+j.val)=(storedTerm (n s) (recordBase (n s) (base s) i.val) s.memory).a j) ∧
      (∀ z,(z<addr .right s ∨ addr .right s+h s*(2*sz .right (n s))≤z)→f.memory z=s.memory z) ∧
      (∀ i : ℕ, 13300 ≤ i → (i<131210 ∨ 131215 < i) → f.indices i=s.indices i) ∧
      (∀ i : ℕ, 32 ≤ i → f.registers i=s.registers i) := by
  obtain ⟨t,f,ex,hf,ct,cp,fr,ix,re⟩:=panel_execute .right s pc apart
  refine ⟨t,f,ex,hf,ct,?_,fr,ix,re⟩
  intro i j
  exact (cp i j).trans (right_word (base s) i.val s.memory j)

open NLARootGeneralGenerator NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeProgram
  NLAFFTClientCauchyDenseCanonicalData

def transposeCode := trProgram 3201 3200 3206 3207

theorem transpose_execute (s : MachineState) (pc : s.pc=0)
    (apart : s.indices 131206+2*n s*(h s+1)≤s.indices 131207) :
    ∃ t f,Step transposeCode (6+transposeClock (h s) (n s)) (s.indices 131207) s f t ∧
      (∀ i : Fin (n s),∀ j : Fin (h s),
        NLAPolynomialDegree.readComplex f.memory (s.indices 131207) (i.val*h s+j.val)=
        NLAPolynomialDegree.readComplex s.memory (s.indices 131206) (j.val*n s+i.val)) := by
  obtain ⟨t,f,ex,words⟩:=transpose_call 3201 3200 3206 3207 s pc (transpose_args _ _ _ _ s)
    (show Separated (h s) (n s) (s.indices 131206) (s.indices 131207) from Or.inr apart)
  refine ⟨t,f,ex,?_⟩
  intro i j
  exact congrFun (congrFun words i) j

end NLARootBatch.Log.Pack
end
