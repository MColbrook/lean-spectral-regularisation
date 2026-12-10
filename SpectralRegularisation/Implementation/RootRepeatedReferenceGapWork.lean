module

public import SpectralRegularisation.Implementation.RootReselectInstalledWork
public import SpectralRegularisation.Implementation.RootOldPoleReferenceDistanceWork
public import SpectralRegularisation.Implementation.SeedOriginalCompleteMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootOldPoleReferenceDistance NLARootOldPoleRootGap NLARootOldPoleEnvelopeAlgebra
  NLARootOldPoleDyadicScale NLARootOldPoleRadiusDyadic
open scoped Matrix.Norms.L2Operator BigOperators

def oldGapExponent (p : Parameters) : ℕ := p.L*(p.n*(p.n-1))+4+2*(p.n*(p.n-1))

/-- Keep the smaller dyadic exponent during a repeated update. Raising a
coarse bound by n-1 would lose the precision budget for the next root solve. -/
theorem installed_gap_scale {p : Parameters} {A : CMatrix p.n} {dir b r f : MachineState} {z : ℂ}
    (h : SelectedAgain p A dir z b r f) :
    ∀ i j : Fin p.n,i≠j → ((2:ℝ)^oldGapExponent p)⁻¹≤‖physicalValues p.n b i-physicalValues p.n b j‖ :=by
  let B:=physicalB p.n b
  let l:=physicalValues p.n b
  have ref:=h.installed.1
  have fac:=charpoly_of_diagonalization B _ _ l ref.left_inverse ref.diagonalization
  have norms:=NLASeedOriginalCompleteMath.nodes_norm B _ _ l ref.left_inverse ref.diagonalization h.installed.2.2.2.1.le
  have hG:=gap_G0_dyadic p.delta p.delta_positive p.level_cover (by have:=p.order;omega : 1≤p.n)
  have hDen : (4:ℝ)^(p.n*(p.n-1))≤(2:ℝ)^(2*(p.n*(p.n-1))):=by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul]
  have dy:=div_lower_dyadic (paperG0 p.n p.delta) ((4:ℝ)^(p.n*(p.n-1)))
    (p.L*(p.n*(p.n-1))+4) (2*(p.n*(p.n-1))) hG (by positivity) hDen
  intro i j ij
  exact dy.trans (charpoly_root_gap_lower p.order B l fac norms _ h.discr.le i j ij)

theorem installed_derivative_scale {p : Parameters} {A : CMatrix p.n} {dir b r f : MachineState} {z : ℂ}
    (h : SelectedAgain p A dir z b r f) (i : Fin p.n) :
    ((2:ℝ)^oldGapExponent p)⁻¹^(p.n-1)≤‖(physicalB p.n b).charpoly.derivative.eval (physicalValues p.n b i)‖ :=by
  exact NLARootOldPoleSeedDiscriminant.derivative_lower _ _ _ _ h.installed.1.left_inverse h.installed.1.diagonalization _
    (by positivity) (installed_gap_scale h) i
end NLARootIndividualReference
end
