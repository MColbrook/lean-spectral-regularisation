module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramOuterDataWork

@[expose] public section

/-! Executed outer induction for physical GS, with an explicit cubic
clock. Each induction step invokes the actually executed column routine. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramOuterLoop
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramParameters NLARootSeedPhysicalGramVector
  NLARootSeedGramSchmidt NLARootSeedPhysicalGramOuterData

def roundClock (n : ℕ) : ℕ := (44*n+28)*n+131*n+247

structure Result (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ)
    (prepared final : MachineState) : Prop
    extends Parameters n source output reference residual frontier final where
  counter : final.indices 92010 = n
  nonzero : ∀ i,c i ≠ 0
  source_vectors : ∀ i : Fin n,matrixColumn n source final.memory i = f i
  columns : ∀ i : Fin n,outputColumn n output final.memory i = scaledGram f c i
  squared_window : ∀ i : Fin n,(127/128:ℝ) ≤ ‖scaledGram f c i‖^2 ∧ ‖scaledGram f c i‖^2 ≤ 1
  memory : ∀ a,a < output ∨ frontier ≤ a → final.memory a = prepared.memory a
  indices : ∀ i,StableIndex i → final.indices i = prepared.indices i
  reals : ∀ i,200 ≤ i → final.registers i = prepared.registers i

theorem roundClock_bound (n : ℕ) : roundClock n ≤ 450*(n+1)^2 := by
  unfold roundClock
  nlinarith

theorem totalClock_bound (n : ℕ) : roundClock n*n+56 ≤ 600*(n+1)^3 := by
  have h1 := Nat.mul_le_mul_right n (roundClock_bound n)
  have h2 : (n+1)^2*n ≤ (n+1)^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left ((n+1)^2) (Nat.le_succ n)
  have h3 : 1 ≤ (n+1)^3 := by
    have hp : 0 < (n+1)^3 := pow_pos (by omega) 3
    omega
  nlinarith

theorem loop_remaining (remaining j n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ)
    (prepared s : MachineState) (hf : LinearIndependent ℂ f)
    (h : Invariant n source output reference residual frontier f c j prepared s)
    (hCount : j+remaining = n) :
    ∃ ticks final scales,execute gramProgram ticks s = some final ∧ final.pc = address 13 ∧
      ticks ≤ roundClock n*remaining+1 ∧
      Result n source output reference residual frontier f scales prepared final := by
  induction remaining generalizing j c s with
  | zero =>
    have hj : j=n := by omega
    let final : MachineState := {s with pc:=address 13}
    refine ⟨1,final,c,?_,rfl,by omega,?_⟩
    · simpa [final,h.counter,h.count,hj] using NLARootSeedPhysicalGramControl.outer_guard s h.pc
    · refine ⟨h.toParameters.pc_transfer _,h.counter.trans hj,h.nonzero,h.source_vectors,?_,?_,h.memory,h.indices,h.reals⟩
      · intro i; exact h.columns i (by simpa [hj] using i.is_lt)
      · intro i; exact h.squared_window i (by simpa [hj] using i.is_lt)
  | succ remaining ih =>
    have hj : j<n := by omega
    rcases outer_round _ _ _ _ _ _ f c j prepared s hf h hj with ⟨t1,mid,nextScales,he1,hClock1,hi⟩
    rcases ih (j+1) nextScales mid hi (by omega) with ⟨t2,final,scales,he2,hpc,hClock2,hw⟩
    have he := NLAScalarTrialSelector.execute_trans gramProgram t1 t2 s mid final he1 he2
    refine ⟨t1+t2,final,scales,he,hpc,?_,hw⟩
    have hm : (44*n+28)*j ≤ (44*n+28)*n := Nat.mul_le_mul_left _ (by omega)
    have hb : t1 ≤ roundClock n := by unfold roundClock;omega
    rw [Nat.mul_succ]
    omega

end NLARootSeedPhysicalGramOuterLoop
end
