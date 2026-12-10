module

public import SpectralRegularisation.Implementation.PhaseTwinEvaluationRuntimeWork
public import SpectralRegularisation.Implementation.PhaseWeightWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseTwinEvaluationWords
open DeterministicSpectralRegularisation NLAPhaseTwinEvaluationProgram NLAPhaseTwinEvaluationExecution
open NLAPhaseTwinEvaluationMetadata NLAPhaseWeightWords

theorem twinProgram_words_correct (k N Q m M ps qs nodes B : ℕ) (hk : 2 ≤ k)
    (hPBefore : ps+2*N ≤ B) (hQBefore : qs+2*Q ≤ B) (hNodesBefore : nodes+2*m ≤ B)
    (D r : ℝ) (z : ℂ) (hD : 1 ≤ D) (hSpacing : 2*(M:ℝ) ≤ D) (hCount : m ≤ M)
    (s : MachineState) (hp : s.pc=0) (hI : Inputs N Q m ps qs nodes B M s)
    (hDWord : s.registers 44=D) (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im)
    (hr : s.registers 43=r)
 :
    ∃ ticks f j,execute (twinProgram k) ticks s=some f ∧ Halted (twinProgram k) f ∧
      f.pc=address k 6+169 ∧ ticks ≤ wholeClock k N Q m M ∧ f.indices 1=j ∧ j ≤ M ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLAPhaseTrialResult.trialValue z D j ∧
      (∀ i<m,‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖/(10*D) ≤
        ‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)-((r:ℂ)*(⟨f.registers 4,f.registers 5⟩:ℂ))*(coefficientPolynomial s.memory qs Q).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖) ∧
      (∀ x : ℕ,x<B ∨ finalEnd k N Q m M B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,40250 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ,45 ≤ v → f.registers v=s.registers v) := by
  apply NLAPhaseTwinEvaluationExecution.twinProgram_correct k N Q m M ps qs nodes B hk
    (coefficientPolynomial s.memory ps N) (coefficientPolynomial s.memory qs Q)
    (fun i=>NLAPolynomialDegree.readComplex s.memory nodes i)
    (coefficientPolynomial_degree s.memory ps N) (coefficientPolynomial_degree s.memory qs Q)
    hPBefore hQBefore hNodesBefore D r z hD hSpacing hCount s hp hI hDWord hzR hzI hr
  · intro i hi;exact (coefficientPolynomial_coeff s.memory ps N i hi).symm
  · intro i hi;exact (coefficientPolynomial_coeff s.memory qs Q i hi).symm
  · intro i hi;rfl

theorem twinProgram_words_in_caller (before after : Program) (stop : Instruction)
    (k N Q m M ps qs nodes B : ℕ) (hk : 2 ≤ k)
    (hPBefore : ps+2*N ≤ B) (hQBefore : qs+2*Q ≤ B) (hNodesBefore : nodes+2*m ≤ B)
    (D r : ℝ) (z : ℂ) (hD : 1 ≤ D) (hSpacing : 2*(M:ℝ) ≤ D) (hCount : m ≤ M)
    (s : MachineState) (hp : s.pc=before.length) (hI : Inputs N Q m ps qs nodes B M s)
    (hDWord : s.registers 44=D) (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im)
    (hr : s.registers 43=r)
 :
    ∃ ticks f j,execute (embedProgram before (twinProgram k) after stop) ticks s=some f ∧ (embedProgram before (twinProgram k) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+(address k 6+169) ∧ ticks ≤ wholeClock k N Q m M ∧ f.indices 1=j ∧ j ≤ M ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLAPhaseTrialResult.trialValue z D j ∧
      (∀ i<m,‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖/(10*D) ≤
        ‖(coefficientPolynomial s.memory ps N).eval (NLAPolynomialDegree.readComplex s.memory nodes i)-((r:ℂ)*(⟨f.registers 4,f.registers 5⟩:ℂ))*(coefficientPolynomial s.memory qs Q).eval (NLAPolynomialDegree.readComplex s.memory nodes i)‖) ∧
      (∀ x : ℕ,x<B ∨ finalEnd k N Q m M B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,40250 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ,45 ≤ v → f.registers v=s.registers v) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,f,j,he,hh,hpf,ht,hj,hjM,hz,hpasses,hm,hi,hrf⟩:=
    twinProgram_words_correct k N Q m M ps qs nodes B hk hPBefore hQBefore hNodesBefore
      D r z hD hSpacing hCount initial rfl (inputs_at_pc hI 0) hDWord hzR hzI hr
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨t,relocateState before.length f,j,?_,?_,?_,ht,hj,hjM,hz,hpasses,hm,hi,hrf⟩
  · simpa only [hstart] using embedProgram_execute before (twinProgram k) after stop t initial f he
  · exact embedProgram_halt_target before (twinProgram k) after stop f hh
  · simp [relocateState,hpf,Nat.add_assoc]

end NLAPhaseTwinEvaluationWords
