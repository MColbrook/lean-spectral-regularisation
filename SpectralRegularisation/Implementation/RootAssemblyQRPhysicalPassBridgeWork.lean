module

public import SpectralRegularisation.Implementation.RootAssemblyQRLivePassDataWork
public import SpectralRegularisation.Implementation.RootBatchQRPhysicalTwoPassWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator InnerProduct

theorem packed_matvec_columnMap {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (v:EuclideanSpace ℂ (Fin k)):
    qrMatVec A v=columnMap A v:=rfl

theorem packed_words_stored {n:ℕ} (s:MachineState) (p:ℕ):storedColumn s p (qrWords s p n):=by
  intro i;exact ⟨rfl,rfl⟩

/-- The actual high-ABI double pass supplies every product error, both
original coefficient vectors and the final residual of the current column. -/
def completed_of_physical {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n))
    (b:Fin n→ℕ) (A:Matrix (Fin n) (Fin k) ℂ) (a f:MachineState)
    (rank:a.indices 178101=k) (dimension:a.indices 178100=n) (bits:a.indices 178103=b ⟨k,next⟩)
    (input:qrWords a (a.indices 178120) n=x ⟨k,next⟩)
    (h:QRStoredTwoPass (b ⟨k,next⟩) A a f):CompletedQRPass next x b A f:=by
  let j:Fin n:=⟨k,next⟩
  let a₁:=qrWords f (f.indices 178153) k
  let a₂:=qrWords f (f.indices 178151) k
  let y₁:=qrWords f (f.indices 178155) n
  let y₂:=qrWords f (f.indices 178121) n
  have u₁:qrWords f (f.indices 178154) n=x j-y₁:=h.u1.trans (by rw [input])
  have u₂:qrWords f (f.indices 178152) n=x j-y₁-y₂:=h.u2.trans (by rw [u₁])
  have scale (l:Fin n):(groupScale (b l))⁻¹=columnAccuracy (b l):=by simp [groupScale,columnAccuracy]
  refine ⟨a₁,a₂,y₁,y₂,(h.frame.indices 178101 (by decide) (by decide) (by decide) (by decide)).trans rank,
    (h.frame.indices 178103 (by decide) (by decide) (by decide) (by decide)).trans bits,
    (h.frame.indices 178100 (by decide) (by decide) (by decide) (by decide)).trans dimension,
    h.frontier.ge,h.savedFirst,h.savedSecond,?_,packed_words_stored _ _,packed_words_stored _ _,?_,?_,?_,?_⟩
  · rw [←u₂];exact packed_words_stored _ _
  · simpa only [input,packed_matvec_columnMap,columnMap_adjoint,scale,a₁,a₂,y₁,y₂,j] using h.a1
  · simpa only [packed_matvec_columnMap,scale,a₁,a₂,y₁,y₂,j] using h.q1
  · simpa only [u₁,packed_matvec_columnMap,columnMap_adjoint,scale,a₁,a₂,y₁,y₂,j] using h.a2
  · simpa only [packed_matvec_columnMap,scale,a₁,a₂,y₁,y₂,j] using h.q2
end NLARootMixedQR
end
