module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankStateWork
public import SpectralRegularisation.Implementation.RootBatchQRPhysicalProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed

def UnitColumns {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ):Prop:=∀ i j,‖A i j‖≤1

theorem unit_columns_extend {n k:ℕ} {A:Matrix (Fin n) (Fin k) ℂ} {B:Matrix (Fin n) (Fin (k+1)) ℂ}
    (prior:UnitColumns A) (last:∀ i:Fin n,‖B i (Fin.last k)‖≤1) (kept:∀ i:Fin n,∀ l:Fin k,B i l.castSucc=A i l):UnitColumns B:=by
  intro i j
  exact Fin.lastCases (last i) (fun l=>by rw [kept];exact prior i l) j

def denseComponent (s:MachineState) (port n:ℕ) (im:Bool) (i j:ℕ):ℝ:=
  s.memory (s.indices port+denseOffset n j i+(if im then 1 else 0))

theorem dense_group_entry {n k:ℕ} {A:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ}
    {s:MachineState} (h:DenseFactors A R s) (i:Fin n) (j:Fin k):
    groupEntry (denseComponent s 178110 n) i.val j.val=A i j:=by
  exact h.columns i j

theorem dense_group_bounds {n k:ℕ} {A:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ}
    {s:MachineState} (h:DenseFactors A R s) (unit:UnitColumns A) (im:Bool) (i:Fin n) (j:Fin k):
    |denseComponent s 178110 n im i.val j.val|≤1:=by
  have hq:=dense_group_entry h i j
  cases im
  · exact (Complex.abs_re_le_norm (groupEntry (denseComponent s 178110 n) i.val j.val)).trans (hq ▸ unit i j)
  · exact (Complex.abs_im_le_norm (groupEntry (denseComponent s 178110 n) i.val j.val)).trans (hq ▸ unit i j)
end NLARootMixedQR
end
