module

/- Interpret genuine radius EndpointSpec arrays in the no-gap branch.
   These are pure array contracts; a later charged client reads the endpoints. -/
public import SpectralRegularisation.Implementation.AnnulusShellChainWork
public import SpectralRegularisation.Implementation.RootRadiusEndpointContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusShellContract
open NLARootRadiusEndpointContract NLARootRadiusEndpoints NLARootRadiusNumerics
  NLAAnnulusShellChain

theorem endpoint_nonnegative_positive (m B : ℕ) (r l u : ℝ)
    (h : EndpointSpec m B r l u) : 0 ≤ l ∧ 0 < u := by
  rcases h.2.2.1 with hz|hp
  · rw [hz.1,hz.2]
    constructor
    · exact le_rfl
    · unfold threshold relativeRadiusError
      positivity
  · exact ⟨hp.1.le,hp.1.trans_le (h.1.trans h.2.1)⟩

theorem endpoint_nonzero_relative (m B : ℕ) (r l u : ℝ)
    (h : EndpointSpec m B r l u) (hl : l ≠ 0) :
    0 < l ∧ u ≤ (1+4*relativeRadiusError m)*l := by
  rcases h.2.2.1 with hz|hp
  · exact (hl hz.1).elim
  · exact ⟨hp.1,(div_le_iff₀ hp.1).mp hp.2⟩

theorem zero_start_prefix (m g : ℕ) (hg : 1 ≤ g) (hgm : g ≤ m)
    (L : Fin m → ℝ) (hNonnegative : ∀ i, 0 ≤ L i) (hMono : Monotone L)
    (hZero : L ⟨g-1,by omega⟩=0) : ∀ i : Fin m, i.val < g → L i=0 := by
  intro i hi
  have hLe : i ≤ (⟨g-1,by omega⟩ : Fin m) := by change i.val ≤ g-1;omega
  have h := hMono hLe
  rw [hZero] at h
  exact le_antisymm h (hNonnegative i)

theorem positive_start_of_not_zero_prefix (m g : ℕ) (hg : 1 ≤ g) (hgm : g ≤ m)
    (L : Fin m → ℝ) (hNonnegative : ∀ i, 0 ≤ L i) (hMono : Monotone L)
    (hNot : ¬ ∀ i : Fin m, i.val < g → L i=0) : 0 < L ⟨g-1,by omega⟩ := by
  by_contra hNotPositive
  have hZero : L ⟨g-1,by omega⟩=0 := by
    have := hNonnegative ⟨g-1,by omega⟩
    linarith
  exact hNot (zero_start_prefix m g hg hgm L hNonnegative hMono hZero)

theorem positive_tail_relative (m B g : ℕ) (hg : 1 ≤ g) (hgm : g ≤ m)
    (r L U : Fin m → ℝ) (hMonoL : Monotone L)
    (hSpec : ∀ i, EndpointSpec m B (r i) (L i) (U i))
    (hPositive : 0 < L ⟨g-1,by omega⟩) :
    ∀ i : Fin m, g-1 ≤ i.val → U i ≤ (1+4*relativeRadiusError m)*L i := by
  intro i hi
  have hLi : 0 < L i := hPositive.trans_le (hMonoL (show (⟨g-1,by omega⟩ : Fin m) ≤ i from hi))
  exact (endpoint_nonzero_relative m B (r i) (L i) (U i) (hSpec i) (ne_of_gt hLi)).2

theorem no_gap_shell_from_specs (m B g h left right : ℕ) (hm : 2 ≤ m)
    (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h < m) (r : Fin m → ℝ) (memory : ℕ → ℝ)
    (hSpec : ∀ i, EndpointSpec m B (r i) (memory (left+i.val)) (memory (right+i.val)))
    (hMonoL : Monotone (fun i : Fin m => memory (left+i.val)))
    (hMonoU : Monotone (fun i : Fin m => memory (right+i.val)))
    (hPositive : 0 < memory (left+(g-1)))
    (hGap : ∀ k, g ≤ k → k ≤ h → memory (left+k) < NLAAnnulusNumerics.psi m*memory (right+(k-1))) :
    0 < memory (left+(g-1)) ∧ memory (left+(g-1)) ≤ memory (right+h) ∧
      memory (right+h) ≤ (1+1/(2:ℝ)^18)*memory (left+(g-1)) ∧
      (∀ i : Fin m, g-1 ≤ i.val → i.val ≤ h →
        memory (left+(g-1)) ≤ r i ∧ r i ≤ memory (right+h)) ∧
      ∃ f : Fin (h-g+2) → Fin m, Function.Injective f ∧
        ∀ i, memory (left+(g-1)) ≤ r (f i) ∧ r (f i) ≤ memory (right+h) := by
  have hRelative := positive_tail_relative m B g hg (by omega) r
    (fun i => memory (left+i.val)) (fun i => memory (right+i.val)) hMonoL hSpec hPositive
  have hWidth := no_gap_shell_width m g h hm hg hgh hhm
    (fun i => memory (left+i)) (fun i => memory (right+i)) hPositive
    (by intro i hgi hih;exact hRelative ⟨i,by omega⟩ hgi)
    (by intro k hgk hkh;simpa only [mul_comm] using hGap k hgk hkh)
  have hEnclosed : ∀ i : Fin m, g-1 ≤ i.val → i.val ≤ h →
      memory (left+(g-1)) ≤ r i ∧ r i ≤ memory (right+h) := by
    intro i hgi hih
    exact ⟨(hMonoL (show (⟨g-1,by omega⟩ : Fin m) ≤ i from hgi)).trans (hSpec i).1,
      (hSpec i).2.1.trans (hMonoU (show i ≤ (⟨h,hhm⟩ : Fin m) from hih))⟩
  have hOrder := hEnclosed ⟨g-1,by omega⟩ le_rfl (by change g-1 ≤ h;omega)
  exact ⟨hPositive,hOrder.1.trans hOrder.2,hWidth,hEnclosed,
    shell_multiplicity_embedding m g h hg hgh hhm r _ _ hEnclosed⟩

end NLAAnnulusShellContract
end
