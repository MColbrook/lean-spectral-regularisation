module

public import SpectralRegularisation.Implementation.RootAssemblyQRResidualAccumulatorStepWork
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation
open scoped BigOperators

theorem word_energy_eq_sum (n:ℕ) (mem:ℕ→ℝ) (base:ℕ) (x:Fin n→ℂ)
    (hre:∀ i:Fin n,mem (base+2*i.val)=(x i).re)
    (him:∀ i:Fin n,mem (base+2*i.val+1)=(x i).im):
    wordEnergy mem base (2*n)=∑ i:Fin n,Complex.normSq (x i):=by
  induction n generalizing base with
  | zero => simp [wordEnergy]
  | succ n ih =>
    have re₀:=hre 0
    have im₀:=him 0
    simp at re₀ im₀
    have tail:=ih (base+2) (fun i=>x i.succ)
      (fun i=>by simpa only [Fin.val_succ,show base+2+2*i.val=base+2*(i.val+1) by omega] using hre i.succ)
      (fun i=>by simpa only [Fin.val_succ,show base+2+2*i.val=base+2*(i.val+1) by omega] using him i.succ)
    rw [show 2*(n+1)=2*n+1+1 by omega,wordEnergy,wordEnergy,Fin.sum_univ_succ]
    rw [show base+1+1=base+2 by omega,tail,re₀,im₀]
    simp only [Complex.normSq_apply,pow_two];ring

theorem word_energy_eq_squared_norm {n:ℕ} (mem:ℕ→ℝ) (base:ℕ) (x:EuclideanSpace ℂ (Fin n))
    (hre:∀ i:Fin n,mem (base+2*i.val)=(x i).re)
    (him:∀ i:Fin n,mem (base+2*i.val+1)=(x i).im):
    wordEnergy mem base (2*n)=‖x‖^2:=by
  rw [word_energy_eq_sum n mem base x hre him,EuclideanSpace.norm_sq_eq]
  simp only [Complex.normSq_eq_norm_sq]
end NLARootMixedQR
end
