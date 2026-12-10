module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation

theorem stored_right_dense_factors {n:ℕ} {Q R:Matrix (Fin n) (Fin n) ℂ} {s f:MachineState}
    (old:DenseFactors Q R s) (q:f.indices 178240=s.indices 178110) (r:f.indices 178241=s.indices 178111)
    (mem:∀ z:ℕ,z<s.indices 31 → f.memory z=s.memory z):
    (∀ i j:Fin n,bankEntry f 178240 n j.val i.val=Q i j) ∧
    (∀ i j:Fin n,bankEntry f 178241 n j.val i.val=R i j):=by
  have sep:=old.separate
  have room:=old.live
  constructor
  · intro i j
    have h:=dense_cell_end j.isLt i.isLt
    have value:=old.columns i j
    unfold bankEntry at *
    rw [q,mem _ (by omega),mem _ (by omega)]
    exact value
  · intro i j
    have h:=dense_cell_end j.isLt i.isLt
    have value:=old.triangular i j
    unfold bankEntry at *
    rw [r,mem _ (by omega),mem _ (by omega)]
    exact value
end NLARootMixedQR
end
