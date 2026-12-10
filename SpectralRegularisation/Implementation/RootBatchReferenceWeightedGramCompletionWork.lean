module

public import SpectralRegularisation.Implementation.RootBatchReferencePaddedMomentQuadraticWork
public import SpectralRegularisation.Implementation.RootBatchMomentSupportReindexWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
open NLALocalIterationMixedMomentContraction NLARootBatch.MomentConstruction
theorem weighted_gram_completion {m:ℕ}(M G:Fin m→Fin m→ℂ)(c:Fin m→ℂ)(ε:ℝ)(pos:0≤ε)
    (active:∀i j,c i≠0 → c j≠0 → ‖M i j-G i j‖≤ε):
    ∃N:Fin m→Fin m→ℂ,quadraticForm N c=quadraticForm M c ∧ ∀i j,‖N i j-G i j‖≤ε:=by
  classical
  let N:=fun i j=>if c i=0 ∨ c j=0 then G i j else M i j
  refine ⟨N,?_,?_⟩
  · unfold quadraticForm
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    by_cases l:c i=0
    · simp [l]
    by_cases r:c j=0
    · simp [r]
    simp [N,l,r]
  · intro i j
    by_cases missing:c i=0 ∨ c j=0
    · simpa [N,missing] using pos
    · rw [show N i j=M i j from if_neg missing]
      exact active i j (fun h=>missing (Or.inl h)) (fun h=>missing (Or.inr h))
theorem quadratic_form_injected {m v:ℕ}(embed:Fin m→Fin v)(inj:Function.Injective embed)
    (M:Fin v→Fin v→ℂ)(c:Fin v→ℂ)(extra:∀b,(∀i,b≠embed i) → c b=0):
    quadraticForm M c=quadraticForm (fun i j=>M (embed i) (embed j)) (fun i=>c (embed i)):=by
  unfold quadraticForm
  rw [sum_injective_support embed inj (fun i=>∑j,star (c i)*M i j*c j) (by intro i nope;simp [extra i nope])]
  apply Finset.sum_congr rfl
  intro i _
  exact sum_injective_support embed inj (fun j=>star (c (embed i))*M (embed i) j*c j)
    (by intro j nope;simp [extra j nope])
end NLARootBatch.MomentGeometry
end
