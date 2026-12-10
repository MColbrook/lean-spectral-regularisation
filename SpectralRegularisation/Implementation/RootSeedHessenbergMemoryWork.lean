module

public import SpectralRegularisation.Implementation.RootSeedMatrixRowCallWork
public import SpectralRegularisation.Implementation.RootSeedMatrixColumnCallWork
public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsMathWork
public import SpectralRegularisation.Implementation.RootSeedStageCompositionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootSeedPairCoefficients

theorem coefficients_congr (r t : ℕ → ℝ) (base : ℕ)
    (h : ∀j, j < 8 → r (base+j)=t (base+j)) :
    coefficients r base=coefficients t base := by
  ext i j
  apply Complex.ext
  · change r (base+2*(2*i.val+j.val))=t (base+2*(2*i.val+j.val))
    exact h _ (by have hi:=i.isLt;have hj:=j.isLt;omega)
  · change r (base+2*(2*i.val+j.val)+1)=t (base+2*(2*i.val+j.val)+1)
    simpa only [Nat.add_assoc] using h (2*(2*i.val+j.val)+1)
      (by have hi:=i.isLt;have hj:=j.isLt;omega)

theorem Cache.pc_transfer {seed s : MachineState} (h : Cache seed s) (pc : ℕ) :
    Cache seed {s with pc:=pc} :=
  h.preserved (fun _ _ => rfl)

theorem cache_normalised {seed s f : MachineState} (hcache : Cache seed s)
    (h : NLARootSeedPairCoefficients.Output s f) : Cache seed f :=
  hcache.preserved (fun i hi => h.indices i (by right;unfold cacheIndex at hi;omega))

theorem cache_saved {seed s : MachineState} (hcache : Cache seed s) :
    Cache seed (saveLeftState s) :=
  hcache.preserved (fun _ _ => rfl)

theorem cache_transposed {seed s : MachineState} (hcache : Cache seed s) :
    Cache seed (transposeRightState s) :=
  hcache.preserved (fun _ _ => rfl)

theorem memory_matrix_transfer {s f : MachineState} (hm : f.memory=s.memory) (base n : ℕ) :
    matrixWords f.memory base n=matrixWords s.memory base n := by rw [hm]

end NLARootSeedHessenbergPair
end
