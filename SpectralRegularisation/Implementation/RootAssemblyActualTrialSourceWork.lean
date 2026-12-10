module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialMatrixIdentityWork
public import SpectralRegularisation.Implementation.RootInitialCandidateFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ActualTrial
open Matrix DeterministicSpectralRegularisation NLAFFTClientCauchyDenseCanonicalData NLAResolventTrueVectors
structure StoredMatrix {rows cols:ℕ} (v:Matrix (Fin rows) (Fin cols) ℂ) (atPort:ℕ) (s:MachineState) : Prop where
  live : s.indices atPort+2*rows*cols≤s.indices 31
  words : rawMatrix s.memory (s.indices atPort) rows cols=v

theorem stored_matrix_transfer {rows cols p:ℕ} {M:Matrix (Fin rows) (Fin cols) ℂ} {s f:MachineState}
    (h:StoredMatrix M p s) (keep:f.indices p=s.indices p) (grow:s.indices 31≤f.indices 31)
    (preserved:∀ x, x < s.indices 31 → f.memory x=s.memory x) : StoredMatrix M p f := by
  refine ⟨keep.symm ▸ h.live.trans grow,?_⟩
  rw [keep,←h.words]
  ext i j
  have hr:=i.isLt
  have hc:=j.isLt
  have bound:=Nat.mul_le_mul_right cols hr
  rw [Nat.succ_mul] at bound
  have live:=h.live
  rw [Nat.mul_assoc] at live
  apply Complex.ext
  · exact preserved _ (by omega)
  · exact preserved _ (by omega)

structure OrdinarySource {n r l : ℕ} (D:SourceData n r l) (s:MachineState) : Prop where
  dim : s.indices 180000=n
  rightRank : s.indices 181210=r
  leftRank : s.indices 181211=l
  old : StoredMatrix (D.X₀ * diagonal D.eigenvals * D.W₀) 120001 s
  x : StoredMatrix D.X₀ 120002 s
  w : StoredMatrix D.W₀ 120003 s
  q : StoredMatrix D.Q 181212 s
  core : StoredMatrix D.F 187173 s
  source : StoredMatrix D.S 181213 s
theorem OrdinarySource.transfer {n r l:ℕ} {D:SourceData n r l} {a f:MachineState} (data:OrdinarySource D a)
    (keep:∀ i∈[180000,181210,181211,120001,120002,120003,181212,187173,181213],f.indices i=a.indices i)
    (grow:a.indices 31≤f.indices 31) (mem:∀ x, x < a.indices 31 → f.memory x=a.memory x) : OrdinarySource D f := by
  exact ⟨(keep _ (by decide)).trans data.dim,(keep _ (by decide)).trans data.rightRank,(keep _ (by decide)).trans data.leftRank,
    stored_matrix_transfer data.old (keep _ (by decide)) grow mem,stored_matrix_transfer data.x (keep _ (by decide)) grow mem,
    stored_matrix_transfer data.w (keep _ (by decide)) grow mem,stored_matrix_transfer data.q (keep _ (by decide)) grow mem,
    stored_matrix_transfer data.core (keep _ (by decide)) grow mem,stored_matrix_transfer data.source (keep _ (by decide)) grow mem⟩
end NLARootBatch.ActualTrial
end
