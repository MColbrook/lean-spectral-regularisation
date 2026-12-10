module


public import SpectralRegularisation.Implementation.RootAssemblyGridGapMinimumWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius

structure Nearest (v : ℂ) (old : ℕ→ℂ) (n : ℕ) (σ : ℝ) : Prop where
  sample : ∃ j : ℕ, j < n ∧ old j≠v ∧ ‖v-old j‖=σ
  bound : σ<8
  lower : ∀ j : ℕ, j < n → old j≠v → σ≤‖v-old j‖

theorem Nearest.exists_old {v : ℂ} {old : ℕ→ℂ} {n : ℕ} {σ : ℝ} (h : Nearest v old n σ) :
    ∃ j : ℕ, j < n ∧ old j≠v ∧ distanceScore v (old j)<64 := by
  obtain ⟨j,hj,hz,eq⟩:=h.sample
  refine ⟨j,hj,hz,?_⟩
  rw [score_eq,←Complex.sq_norm,eq]
  have pos : 0≤σ:=eq ▸ norm_nonneg _
  nlinarith only [h.bound,pos]

theorem Nearest.threshold {v : ℂ} {old : ℕ→ℂ} {n j : ℕ} {σ : ℝ} (h : Nearest v old n σ)
    (hj : j<n) (ne : old j≠v) (pair : ∀ i : ℕ, i < n → old i≠v → ‖v-old j‖≤‖v-old i‖) :
    σ≤l1 (v-old j) ∧ l1 (v-old j)≤2*σ := by
  obtain ⟨k,hk,hz,eq⟩:=h.sample
  have vnorm:=le_antisymm ((pair k hk hz).trans_eq eq) (h.lower j hj ne)
  simpa only [vnorm] using gap_sandwich (v-old j)

end NLARootAssemblyGridRadius
end
