module

public import SpectralRegularisation.Implementation.RootStableResultWork

@[expose] public section

/-! Exact base case for the strengthened stable root contract.
Attribution: the physical base endpoint and the finite-root product conversion
reuse the proofs in RootBaseEndpointWork and RootRecursiveOutputWork.
The same18-entry base code is executed; no new root algorithm is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStableBase
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAComplexProjectionMemory NLARootBaseExecution NLARootStableResult NLARootResidualCover

theorem baseProgram_stablePost (m b source arena : ℕ) (hm : m ≤ 1) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute baseProgram ticks initial=some final ∧ Halted baseProgram final ∧
      ticks ≤ 17 ∧ final.pc=17 ∧ RootCallPost m b arena p initial final := by
  obtain ⟨ticks,final,hRun,hHalt,hClock,hPc,hCount,hOutput,hFront,hRead,hLength,hExact,
    hMemory,hStack,hIndex,hReal⟩:=NLARootBaseEndpoint.baseProgram_correct m source arena hm p
      hMonic hDegree initial hpc hM hSource hArena hWords
  let values : Fin m→ℂ:=fun _=>-p.coeff 0
  have hCases : m=0 ∨ m=1 := by omega
  have hList : (List.finRange m).map values=outputRoots m p := by
    rcases hCases with h0|h1
    · simp [h0,values,outputRoots]
    · simp [h1,values,outputRoots]
  have hProduct : (∏ i,(X-C (values i)))=p := by
    rcases hCases with h0|h1
    · simpa [h0,values,outputRoots] using hExact.symm
    · simpa [h1,values,outputRoots] using hExact.symm
  refine ⟨ticks,final,hRun,hHalt,hClock,hPc,?_⟩
  refine ⟨⟨hCount,?_,?_,?_,hStack,?_,?_,?_⟩,hOutput,hFront,hIndex 33000 (by decide)⟩
  · simpa only [hOutput] using Nat.le_refl arena
  · simpa only [hOutput,hFront] using Nat.le_refl (arena+2*m)
  · refine ⟨values,?_,?_⟩
    · rw [hOutput,hList];exact hRead
    · rw [hProduct,sub_self]
      simpa [coefficientNorm] using
        (show (0:ℝ) ≤ (1/2:ℝ)^(effectiveRequest m b) by positivity)
  · intro x hx;exact hMemory x (Or.inl hx)
  · intro i hi;exact hIndex i (by omega)
  · intro i hi;exact hReal i (by omega)

end NLARootStableBase
end
