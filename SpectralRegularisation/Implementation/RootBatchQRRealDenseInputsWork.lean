module

public import SpectralRegularisation.Implementation.RootBatchQRDenseWordPlanesWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseColumnReaderWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseUnitColumnsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootMixedQR

theorem qr_inputs_of_dense_factors {N m B : ℕ} {a : MachineState} {Q : Matrix (Fin N) (Fin m) ℂ} {R : Matrix (Fin m) (Fin m) ℂ}
    (factor : DenseFactors Q R a) (unit : UnitColumns Q) (afterBank : B+8*N≤a.indices 178110) :
    QRReplayInputs a N m B (qrDensePlanes a N) ∧
    (∀ (i : Fin N) (j : Fin m),groupEntry (qrDensePlanes a N false) i.val j.val=Q i j) ∧
    ∀ (i : Fin m) (j : Fin N),groupEntry (qrDensePlanes a N true) i.val j.val=Qᴴ i j:=by
  apply qr_dense_prefix_inputs a Q factor.size afterBank _ _ unit
  · intro j hj
    have bound:=(dense_q_column factor ⟨j,hj⟩).2
    change denseStart (a.indices 178110) N j+2*N≤a.indices 178111 at bound
    have cap:=factor.live
    change denseStart (a.indices 178110) N j+2*N≤a.indices 31
    omega
  · intro i j
    have eq:=(dense_q_column factor j).1
    exact congrArg (fun v:EuclideanSpace ℂ (Fin N)=>v i) eq
end NLARootBatch.Packed
end
