module

public import SpectralRegularisation.Implementation.RootBatchInstallTriangularDescriptorWork
public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLANodewiseQuotient
open scoped BigOperators

def gramPlane (R:ℕ→ℕ→ℂ) (p:Bool) (i k:ℕ):ℝ:=complexPlane p (star (R k i)/4)
def gramEntry (R:ℕ→ℕ→ℂ) (n i j:ℕ):ℂ:=∑ k∈Finset.range n,star (R k i)*R k j

theorem gram_cached_product (R:ℕ→ℕ→ℂ) (s:MachineState) (n i j:ℕ)
    (input:∀ k<n,complexWord s.memory (s.indices 132790+2*k)=R k j):
    4*trueComplexProduct (installedR s) n (gramPlane R) i=gramEntry R n i j:=by
  unfold trueComplexProduct gramEntry
  rw [Finset.mul_sum];apply Finset.sum_congr rfl
  intro k hk
  have kb:=Finset.mem_range.mp hk
  have x: (⟨rawComponent (installedR s) false k,rawComponent (installedR s) true k⟩:ℂ)=R k j:=
    (installed_r_input s k).trans (input k kb)
  have coeff:(⟨gramPlane R false i k,gramPlane R true i k⟩:ℂ)=star (R k i)/4:=by change (⟨(star (R k i)/4:ℂ).re,(star (R k i)/4:ℂ).im⟩:ℂ)=_;rfl
  rw [x,coeff];ring

theorem gram_entry_eq_inner {n:ℕ} (R:CMatrix n) (entries:ℕ→ℕ→ℂ) (read:∀ i j:Fin n,entries i.val j.val=R i j)
    (i j:Fin n):gramEntry entries n i.val j.val=(Rᴴ*R) i j:=by
  unfold gramEntry
  rw [Finset.sum_range,Matrix.mul_apply];apply Finset.sum_congr rfl
  intro k _
  rw [read k i,read k j]
  rfl
end NLARootBatch.MomentConstruction
end
