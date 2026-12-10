module

public import SpectralRegularisation.Implementation.SeedOriginalSuffixGeometryWork
public import SpectralRegularisation.Implementation.SeedOriginalSuffixProductsWork
public import SpectralRegularisation.Implementation.RootSeedOriginalCertificateWork

@[expose] public section

/-! Actual final X,Y are both inverses and actually diagonalize B. Only the
retained initial reduction/unitary identities and T/nu geometry are used;
S shape, recurrence and the physical inverse are already computed. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalSuffix
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAComplexSelectionMemory
open scoped BigOperators

theorem Result.algebra {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (hR : initial.indices 18+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hL : initial.indices 17+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hU : initial.indices 91063+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 91064+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hTspan : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hVspan : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31)
    (hRL : readMatrix initial.memory (initial.indices 18) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 17) (initial.indices 0)=1)
    (hLR : readMatrix initial.memory (initial.indices 17) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 18) (initial.indices 0)=1)
    (hUW : readMatrix initial.memory (initial.indices 91063) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91064) (initial.indices 0)=1)
    (hWU : readMatrix initial.memory (initial.indices 91064) (initial.indices 0)*
      readMatrix initial.memory (initial.indices 91063) (initial.indices 0)=1)
    (hT : (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)).IsUpperTriangular)
    (hValues : ∀ i : Fin (initial.indices 0),word initial.memory (initial.indices 91081) i.val=
      (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i i) :
    let X:=readMatrix final.memory (final.indices 91084) (initial.indices 0)
    let Y:=readMatrix final.memory (final.indices 91085) (initial.indices 0)
    let B:=readMatrix final.memory (final.indices 91086) (initial.indices 0)
    X*Y=1 ∧ Y*X=1 ∧
      B=X*Matrix.diagonal (fun i : Fin (initial.indices 0)=>word final.memory (final.indices 91081) i.val)*Y := by
  have hCurrentValues : ∀ i : Fin (initial.indices 0),word final.memory (final.indices 91081) i.val=
      (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i i :=
    fun i=>(h.values hVspan i).trans (hValues i)
  have hCurrentRecurrence : ∀ i j : Fin (initial.indices 0),i < j →
      (word final.memory (final.indices 91081) j.val-
        (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i i)*
        (readMatrix final.memory (final.indices 91082) (initial.indices 0)) i j=
      ∑ k : Fin (initial.indices 0),if i < k then
        (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i k*
          (readMatrix final.memory (final.indices 91082) (initial.indices 0)) k j else 0 := by
    intro i j hij
    rw [h.values hVspan j]
    exact h.recurrence i j hij
  have hpure:=NLARootSeedOriginalCertificate.seed_algebra
    (readMatrix initial.memory (initial.indices 18) (initial.indices 0))
    (readMatrix initial.memory (initial.indices 17) (initial.indices 0))
    (readMatrix initial.memory (initial.indices 91063) (initial.indices 0))
    (readMatrix initial.memory (initial.indices 91064) (initial.indices 0))
    (readMatrix initial.memory (initial.indices 91080) (initial.indices 0))
    (readMatrix final.memory (final.indices 91082) (initial.indices 0))
    (readMatrix final.memory (final.indices 91083) (initial.indices 0))
    (fun i : Fin (initial.indices 0)=>word final.memory (final.indices 91081) i.val)
    hRL hLR hUW hWU hT h.upper h.one h.physical_inverses.1 hCurrentValues hCurrentRecurrence
  dsimp only
  rw [h.x hR hU,h.y hL hW,h.b hR hL hU hW hTspan]
  exact hpure

end NLASeedOriginalSuffix
end
