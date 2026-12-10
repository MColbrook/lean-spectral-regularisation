module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapProbeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

/-- Copying each internal node's right child in reverse index order gives
exact maxima for all the dyadic search intervals of a sorted leaf array. -/
theorem heap_keys_from_links (H B:ℕ) (keys mem:ℕ→ℝ)
    (leaves:∀ j,j<2^H → mem (B+(2^H+j))=keys j)
    (links:∀ i : ℕ, 0 < i → i < 2^H → mem (B+i)=mem (B+(i+i+1))):
    HeapKeys H B keys mem:=by
  have walk (rem level:ℕ) (sum:level+rem=H) (j:ℕ) (bound:j<2^level):
      mem (B+(2^level+j))=keys ((j+1)*2^rem-1):=by
    induction rem generalizing level j with
    | zero=>
      have eq:level=H:=by omega
      simpa [eq] using leaves j (by simpa [←eq] using bound)
    | succ k ih=>
      let node:=2^level+j
      have p:0 < (2:ℕ)^level:=by positivity
      have nle:2^(level+1)≤(2:ℕ)^H:=Nat.pow_le_pow_right (by decide) (by omega)
      have z:node<2^H:=by dsimp [node];rw [pow_succ] at nle;omega
      have jp:j+j+1<2^(level+1):=by rw [pow_succ];omega
      rw [links node (by dsimp [node];omega) z,
        show node+node+1=2^(level+1)+(j+j+1) by dsimp [node];rw [pow_succ];omega,
        ih (level+1) (by omega) (j+j+1) jp]
      congr 1
      have eq:(j+j+1+1)*2^k=(j+1)*2^(k+1):=by rw [pow_succ];ring
      rw [eq]
  intro level lev j bound
  exact walk (H-level) level (by omega) j bound
end NLARootBatch.MomentGeometry
end
