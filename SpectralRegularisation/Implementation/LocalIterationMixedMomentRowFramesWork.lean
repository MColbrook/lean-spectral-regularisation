module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentExecutionDataWork

@[expose] public section

/-! Attributed ordinary four-stage memory-frame composition. Keeping
the states and arena bounds abstract avoids expanding closed kernels. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentRowFrames
open DeterministicSpectralRegularisation

theorem memory_tail (B m t Q P D E : ℕ) (initial q p d final : MachineState)
    (hQP : Q+2*m=P) (hPD : P+2*m=D) (hDE : D+2=E)
    (hq : ∀ x : ℕ,x<Q ∨ Q+2*m ≤ x → q.memory x=initial.memory x)
    (hp : ∀ x : ℕ,x<P ∨ P+2*m ≤ x → p.memory x=q.memory x)
    (hd : ∀ x : ℕ,x<D ∨ D+2 ≤ x → d.memory x=p.memory x)
    (hf : ∀ x : ℕ,x≠B+2*t → x≠B+2*t+1 → final.memory x=d.memory x) :
    ∀ x : ℕ,(x < B+2*t ∨ B+2*t+2 ≤ x) → (x<Q ∨ E ≤ x) → final.memory x=initial.memory x := by
  intro x hOut hScratch
  exact (hf x (by omega) (by omega)).trans
    ((hd x (by omega)).trans ((hp x (by omega)).trans (hq x (by omega))))

end NLALocalIterationMixedMomentRowFrames
end
