module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramInnerRoundWork

@[expose] public section

/-! The full executed inner projection loop and its initialized entry.
Positivity of the completed residual follows from LI through Mathlib GS,
and is therefore not a numerical or future-trace input assumption. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramInnerLoop
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramControl NLARootSeedPhysicalGramInnerData
  NLARootSeedPhysicalGramInnerRound NLARootSeedPhysicalGramVector
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt NLARootSeedPhysicalGramMath

structure Result (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial final : MachineState) : Prop
    extends Parameters n source output reference residual frontier final where
  column : final.indices 92010 = j.val
  reference_vector : vector n 1 reference final.memory = f j
  residual_vector : vector n 1 residual final.memory = partialResidual (scaledGram f c) f j j.val
  columns : ∀ i : Fin n,i.val < j.val → outputColumn n output final.memory i = scaledGram f c i
  memory : ∀ a,a < residual ∨ frontier ≤ a → final.memory a = initial.memory a
  indices : ∀ i,90000 ≤ i → i ≠ 92011 → i ≠ 92012 → final.indices i = initial.indices i
  reals : ∀ i,200 ≤ i → final.registers i = initial.registers i

theorem loop_remaining (remaining k n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier f c j k initial s)
    (hCount : k+remaining = j.val) :
    ∃ ticks final,execute gramProgram ticks s = some final ∧ final.pc = address 10 ∧
      ticks ≤ (44*n+28)*remaining+1 ∧
      Result n source output reference residual frontier f c j initial final := by
  induction remaining generalizing k s with
  | zero =>
    have hk : k=j.val := by omega
    let final : MachineState := {s with pc:=address 10}
    refine ⟨1,final,?_,rfl,by omega,?_⟩
    · simpa [final,h.counter,h.column,hk] using inner_guard s h.pc
    · refine ⟨h.toParameters.pc_transfer _,h.column,h.reference_vector,?_,h.columns,h.memory,h.indices,h.reals⟩
      simpa only [hk] using h.residual_vector
  | succ remaining ih =>
    have hk : k < j.val := by omega
    rcases inner_round _ _ _ _ _ _ f c j k initial s h hk with ⟨t1,mid,he1,hpc1,hClock1,hi⟩
    rcases ih (k+1) mid hi (by omega) with ⟨t2,final,he2,hpc2,hClock2,hw⟩
    have he := NLAScalarTrialSelector.execute_trans gramProgram t1 t2 s mid final he1 he2
    refine ⟨t1+t2,final,he,hpc2,?_,hw⟩
    rw [Nat.mul_succ]
    omega

theorem initialized_inner_loop (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial : MachineState) (hp : initial.pc = address 5)
    (h : Parameters n source output reference residual frontier initial)
    (hJ : initial.indices 92010 = j.val)
    (hr : vector n 1 reference initial.memory = f j)
    (hv : vector n 1 residual initial.memory = f j)
    (hu : ∀ i : Fin n,i.val < j.val → outputColumn n output initial.memory i = scaledGram f c i) :
    ∃ ticks final,execute gramProgram ticks initial = some final ∧ final.pc = address 10 ∧
      ticks ≤ (44*n+28)*j.val+4 ∧
      Result n source output reference residual frontier f c j initial final := by
  have hs := innerSetup_execution {initial with pc:=0} rfl
  have hc := execute_call 5 6 innerSetup (by decide) rfl initial
    (innerSetupState initial) hp 2 hs.1 hs.2
  have hi := setup_invariant _ _ _ _ _ _ f c j initial h hJ hr hv hu
  rcases loop_remaining j.val 0 n source output reference residual frontier f c j initial
    (callResult 5 6 (innerSetupState initial)) hi (by omega) with ⟨ticks,final,he,hpc,hClock,hw⟩
  have hall := NLAScalarTrialSelector.execute_trans gramProgram 3 ticks initial
    (callResult 5 6 (innerSetupState initial)) final hc he
  exact ⟨3+ticks,final,hall,hpc,by omega,hw⟩

theorem residual_positive (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial final : MachineState) (hf : LinearIndependent ℂ f) (hc : ∀ i,c i ≠ 0)
    (h : Result n source output reference residual frontier f c j initial final) :
    0 < NLAVectorSquaredSumProgram.value n 1 residual final.memory := by
  rw [NLAVectorProjectionEuclidean.value_norm,h.residual_vector]
  exact completed_residual_positive f c hf hc j

end NLARootSeedPhysicalGramInnerLoop
end
