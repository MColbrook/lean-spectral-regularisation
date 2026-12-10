module

public import SpectralRegularisation.Implementation.StructuredNodeExtensionRootWork
public import SpectralRegularisation.Implementation.StructuredInversePaddingAlgebraWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredNodeExtensionValues
open Matrix DeterministicSpectralRegularisation NLAFixedRankMatrixRecursion
  NLAMatrixPaddingMemory NLAStructuredInversePaddingAlgebra

def nodeList (memory : ℕ → ℝ) (base count : ℕ) (i : Fin count) : ℂ :=
  ⟨memory (base+2*i.val),memory (base+2*i.val+1)⟩

theorem extension_words (n N source output : ℕ) (hN : n ≤ N) (before after : ℕ → ℝ)
    (hOld : ∀ j<2*n, after (output+j)=before (source+j))
    (hNew : ∀ j<N-n, after (output+2*(n+j))=(17:ℝ)+(n+j:ℕ) ∧ after (output+2*(n+j)+1)=0) :
    nodeList after output N=extendedNodes n N hN (nodeList before source n) := by
  funext i
  obtain ⟨i,rfl⟩ := (paddingEquiv n N hN).surjective i
  rcases i with i|i
  · rw [extendedNodes_old]
    apply Complex.ext <;> dsimp [nodeList] <;> rw [paddingEquiv_inl_value]
    · exact hOld _ (by have hi:=i.isLt;omega)
    · have hAddress : output+2*i.val+1=output+(2*i.val+1) := by omega
      rw [hAddress,hOld _ (by have hi:=i.isLt;omega)]
      congr 1
  · rw [extendedNodes_new]
    apply Complex.ext <;> dsimp [nodeList] <;> rw [paddingEquiv_inr_value]
    · rw [(hNew i.val i.isLt).1]
      push_cast
      ring
    · exact (hNew i.val i.isLt).2

theorem extension_injective (n N source output : ℕ) (hN : n ≤ N) (before after : ℕ → ℝ)
    (hOld : ∀ j<2*n, after (output+j)=before (source+j))
    (hNew : ∀ j<N-n, after (output+2*(n+j))=(17:ℝ)+(n+j:ℕ) ∧ after (output+2*(n+j)+1)=0)
    (hInjective : Function.Injective (nodeList before source n)) (hBound : ∀ i, ‖nodeList before source n i‖ ≤ 16) :
    Function.Injective (nodeList after output N) := by
  rw [extension_words n N source output hN before after hOld hNew]
  exact extendedNodes_injective n N hN _ hInjective hBound

end NLAStructuredNodeExtensionValues

