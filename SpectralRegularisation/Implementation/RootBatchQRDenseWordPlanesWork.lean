module

public import SpectralRegularisation.Implementation.RootBatchQRReplayPrefixStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLANodewiseQuotient

def qrDenseWord (a : MachineState) (N i j : ℕ):ℂ:=complexWord a.memory (qrDenseColumnBase a N j+2*i)

def qrDensePlanes (a : MachineState) (N : ℕ) (adj imag : Bool) (i j : ℕ):ℝ:=
  complexPlane imag (if adj then star (qrDenseWord a N j i) else qrDenseWord a N i j)

theorem qr_planes_primal (a : MachineState) (N i j : ℕ) :
    groupEntry (qrDensePlanes a N false) i j=qrDenseWord a N i j:=by rfl

theorem qr_planes_adjoint (a : MachineState) (N i j : ℕ) :
    groupEntry (qrDensePlanes a N true) i j=star (qrDenseWord a N j i):=by rfl

theorem qr_dense_prefix_inputs {N m B : ℕ} (a : MachineState) (Q : Matrix (Fin N) (Fin m) ℂ)
    (size : m≤N) (afterBank : B+8*N≤a.indices 178110)
    (live : ∀ j,j<m → qrDenseColumnBase a N j+2*N≤a.indices 31)
    (read : ∀ (i : Fin N) (j : Fin m),qrDenseWord a N i.val j.val=Q i j) (unit : ∀ i j,‖Q i j‖≤1) :
    QRReplayInputs a N m B (qrDensePlanes a N) ∧
    (∀ (i : Fin N) (j : Fin m),groupEntry (qrDensePlanes a N false) i.val j.val=Q i j) ∧
    ∀ (i : Fin m) (j : Fin N),groupEntry (qrDensePlanes a N true) i.val j.val=Qᴴ i j:=by
  have amp (i j : ℕ) (hi : i<N) (hj : j<m) : ‖qrDenseWord a N i j‖≤1:=by
    rw [read ⟨i,hi⟩ ⟨j,hj⟩];apply unit
  have components (p : Bool) (z : ℂ) (small : ‖z‖≤1) : |complexPlane p z|≤1:=by
    cases p
    · exact (Complex.abs_re_le_norm z).trans small
    · exact (Complex.abs_im_le_norm z).trans small
  refine ⟨⟨size,afterBank,live,?_,?_⟩,fun i j=>(qr_planes_primal a N _ _).trans (read i j),?_⟩
  · intro j hj adj p i hi;cases adj <;> rfl
  · intro adj p i hi j hj;cases adj
    · exact components p _ (amp i j hi hj)
    · apply components;simpa using amp j i hj hi
  · intro i j;rw [qr_planes_adjoint,read j i];rfl
end NLARootBatch.Packed
end
