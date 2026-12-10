module

public import SpectralRegularisation.Implementation.RootBatchQRSignActualPenaltyPlaneWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyOriginalProxyWordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootLocalStagePotential
theorem proxy_source_under_frame {a h:MachineState} (n:ℕ) (ptr:h.indices 118000=a.indices 118000)
    (live:a.indices 118000+2*(n*n)≤a.indices 31) (mem:∀ x,x<a.indices 31 → h.memory x=a.memory x) (i j:Fin n):
    proxySourceWord h n i j=proxySourceWord a n i j:=by
  have idx:i.val*n+j.val<n*n:=by
    have q:=Nat.mul_le_mul_right n (show i.val+1≤n from i.isLt)
    rw [Nat.add_mul,one_mul] at q;omega
  simp only [proxySourceWord,NLAPolynomialDegree.readComplex,ptr]
  congr 1 <;> apply mem <;> omega
end NLARootBatch.Proxy
end
