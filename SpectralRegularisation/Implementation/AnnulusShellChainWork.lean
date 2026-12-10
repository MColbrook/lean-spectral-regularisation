module

/- No-gap endpoint chains give the thin shell in the source annulus search.
   Multiplicity is retained by an injective map of finite index types. -/
public import SpectralRegularisation.Implementation.AnnulusShellNumericsWork
public import SpectralRegularisation.Implementation.RootSplitNumericsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusShellChain
open NLAAnnulusNumerics NLARootRadiusNumerics NLAAnnulusShellNumerics

theorem endpoint_chain (d g : ℕ) (L U : ℕ → ℝ) (α ψ : ℝ)
    (hα : 0 ≤ α) (hψ : 0 ≤ ψ)
    (hWidth : ∀ i, i ≤ d → U (g+i) ≤ α*L (g+i))
    (hGap : ∀ i, i < d → L (g+i+1) ≤ ψ*U (g+i)) :
    U (g+d) ≤ α*(ψ*α)^d*L g := by
  induction d with
  | zero => simpa using hWidth 0 le_rfl
  | succ d ih =>
    have hOld := ih (by intro i hi;exact hWidth i (by omega))
      (by intro i hi;exact hGap i (by omega))
    calc
      U (g+(d+1)) ≤ α*L (g+d+1) := by
        simpa only [Nat.add_assoc] using hWidth (d+1) le_rfl
      _ ≤ α*(ψ*U (g+d)) := mul_le_mul_of_nonneg_left (hGap d (by omega)) hα
      _ ≤ α*(ψ*(α*(ψ*α)^d*L g)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOld hψ) hα
      _ = α*(ψ*α)^(d+1)*L g := by rw [pow_succ];ring

theorem no_gap_shell_width (m g h : ℕ) (hm : 2 ≤ m)
    (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h < m) (L U : ℕ → ℝ)
    (hPositive : 0 < L (g-1))
    (hWidth : ∀ i, g-1 ≤ i → i ≤ h → U i ≤ (1+4*relativeRadiusError m)*L i)
    (hGap : ∀ k, g ≤ k → k ≤ h → L k < psi m*U (k-1)) :
    U h ≤ (1+1/(2:ℝ)^18)*L (g-1) := by
  let d := h+1-g
  let α := 1+4*relativeRadiusError m
  let q := psi m*α
  have hα : 0 ≤ α := by dsimp [α];unfold relativeRadiusError;positivity
  have hψ : 1 ≤ psi m := (one_lt_psi (by omega : 0 < m)).le
  have hα1 : 1 ≤ α := by
    have hρ : 0 ≤ relativeRadiusError m := by unfold relativeRadiusError;positivity
    dsimp [α]
    linarith
  have hq : 1 ≤ q := by dsimp [q];nlinarith only [hψ,hα1]
  have hαq : α ≤ q := by dsimp [q];nlinarith only [hψ,hα]
  have hChain := endpoint_chain d (g-1) L U α (psi m) hα (by linarith)
    (by intro i hi;apply hWidth <;> dsimp [d] at hi ⊢ <;> omega)
    (by
      intro i hi
      have h := hGap (g-1+i+1) (by omega) (by dsimp [d] at hi;omega)
      have heq : g-1+i+1-1=g-1+i := by omega
      rw [heq] at h
      exact h.le)
  have hPower : q^(d+1) ≤ q^(m+1) := pow_le_pow_right₀ hq (by dsimp [d];omega)
  calc
    U h = U (g-1+d) := by congr 1;dsimp [d];omega
    _ ≤ α*q^d*L (g-1) := hChain
    _ ≤ q*q^d*L (g-1) := by gcongr
    _ = q^(d+1)*L (g-1) := by rw [pow_succ];ring
    _ ≤ q^(m+1)*L (g-1) := mul_le_mul_of_nonneg_right hPower hPositive.le
    _ ≤ (1+1/(2:ℝ)^18)*L (g-1) :=
      mul_le_mul_of_nonneg_right (shell_width_power_bound m hm) hPositive.le

theorem shell_encloses_index_interval (m g h : ℕ) (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h < m)
    (r L U : ℕ → ℝ)
    (hMonoL : ∀ i j, i ≤ j → j < m → L i ≤ L j)
    (hMonoU : ∀ i j, i ≤ j → j < m → U i ≤ U j)
    (hLower : ∀ i, i < m → L i ≤ r i) (hUpper : ∀ i, i < m → r i ≤ U i) :
    ∀ i, g-1 ≤ i → i ≤ h → L (g-1) ≤ r i ∧ r i ≤ U h := by
  intro i hgi hih
  exact ⟨(hMonoL (g-1) i hgi (by omega)).trans (hLower i (by omega)),
    (hUpper i (by omega)).trans (hMonoU i h hih hhm)⟩

theorem shell_multiplicity_embedding (m g h : ℕ) (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h < m)
    (r : Fin m → ℝ) (a b : ℝ)
    (hEnclosed : ∀ i : Fin m, g-1 ≤ i.val → i.val ≤ h → a ≤ r i ∧ r i ≤ b) :
    ∃ f : Fin (h-g+2) → Fin m, Function.Injective f ∧ ∀ i, a ≤ r (f i) ∧ r (f i) ≤ b := by
  let f : Fin (h-g+2) → Fin m := fun i => ⟨g-1+i.val,by have := i.isLt;omega⟩
  refine ⟨f,?_,?_⟩
  · intro i j hij
    have hval := congrArg Fin.val hij
    dsimp [f] at hval
    apply Fin.ext
    omega
  · intro i
    apply hEnclosed <;> dsimp [f] <;> have := i.isLt <;> omega

theorem balanced_shell_count (m : ℕ) (hm : 200 < m) :
    NLARootSplitNumerics.upperCount m-NLARootSplitNumerics.lowerCount m+2 =
      m-2*NLARootSplitNumerics.lowerCount m+2 := by
  have h := NLARootSplitNumerics.balanced_counts m hm
  unfold NLARootSplitNumerics.upperCount
  omega

end NLAAnnulusShellChain
end
