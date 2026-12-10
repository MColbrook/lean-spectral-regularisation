module

public import SpectralRegularisation.Implementation.RootBatchQRPreparedInputWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootMixedQR

structure QRColumnStart {N j : ℕ} (s : MachineState) (b B : ℕ) (Q : Matrix (Fin N) (Fin j) ℂ)
    (R : Matrix (Fin j) (Fin j) ℂ) (x : EuclideanSpace ℂ (Fin N)) : Prop where
  table : MatchedQRBank s b Q
  dense : DenseFactors Q R s
  place : QRPlanePlacement s N B
  above : B+8*N≤s.indices 178110
  dim : s.indices 178100=N
  rank : s.indices 178101=j
  precision : s.indices 178103=b
  live : s.indices 178120+2*N≤s.indices 31
  vector : qrWords s (s.indices 178120) N=x

theorem qr_column_start_of_guard {N j b B : ℕ} {a f : MachineState} {Q : Matrix (Fin N) (Fin j) ℂ}
    {R : Matrix (Fin j) (Fin j) ℂ} {x : EuclideanSpace ℂ (Fin N)}
    (ready : QRPreparedBank a f b B Q R) (above : B+8*N≤a.indices 178110)
    (live : a.indices 178120+2*N≤a.indices 31) (vector : qrWords a (a.indices 178120) N=x)
    (out : a.indices 178120+2*N≤B ∨ B+8*N≤a.indices 178120) :
    QRColumnStart f b B Q R x:=by
  have data:=ready.input_words live out
  obtain ⟨mat,bank,pq,aq⟩:=ready.table
  exact ⟨⟨mat,bank,pq,aq⟩,ready.persistent,ready.placement,ready.qbase ▸ above,(bank false).dim,(bank false).rank,
    ready.bits,data.1,data.2.trans vector⟩
end NLARootBatch.Packed
end
