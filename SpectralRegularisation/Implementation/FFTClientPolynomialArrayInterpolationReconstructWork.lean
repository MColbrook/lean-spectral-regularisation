module

/- Attributed source port of PolynomialArrayInterpolationReconstructWork; original pinned source SHA256 95b8b93865495dc63d1d6761312025085743b46f767a16284bc2c1356717a91d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationCallerWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationReconstruct
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialArrayInterpolationProgram NLAFFTClientPolynomialArrayInterpolationData
open NLAFFTClientPolynomialArrayInterpolationInvariant NLAFFTClientPolynomialArrayInterpolationCaller

def Values (memory : ℕ → ℝ) (source E L : ℕ) (p : ℕ → Polynomial ℂ) : Prop :=
  ∀ row<E, ∀ point<L, rowValues memory source E row point=(p row).eval (point:ℂ)

def Coefficients (memory : ℕ → ℝ) (output E L : ℕ) (p : ℕ → Polynomial ℂ) : Prop :=
  ∀ row<E, ∀ i<L, NLAPolynomialDegree.readComplex memory output (row*L+i)=(p row).coeff i

theorem rowInterpolant_eq (memory : ℕ → ℝ) (source E L row : ℕ)
    (p : ℕ → Polynomial ℂ) (hr : row<E)
    (hd : ∀ j<E, (p j).degree<(L:WithBot ℕ)) (hv : Values memory source E L p) :
    rowInterpolant memory source E L row=p row := by
  exact (NLAPolynomialInterpolationAlgebra.interpolant_unique L (fun i => (i:ℂ))
    (rowValues memory source E row) (NLAFFTClientIntegerNodeInterpolation.natural_nodes_distinct L)
    (p row) (hd row hr) (fun i hi => (hv row hr i hi).symm)).symm

theorem completed_reconstruct (memory initial : ℕ → ℝ) (source output E L : ℕ)
    (p : ℕ → Polynomial ℂ) (hd : ∀ j<E, (p j).degree<(L:WithBot ℕ))
    (hv : Values initial source E L p) (hc : Completed memory initial source output E E L) :
    Coefficients memory output E L p := by
  intro row hr i hi
  rw [hc row hr i hi,rowInterpolant_eq initial source E L row p hr hd hv]

/-- Reconstruction has no supplied interpolant: ordinary value words and the
degree bound determine each polynomial by distinct generated integer nodes. -/
theorem arrayProgram_in_caller_reconstruct (before after : Program) (stop : Instruction)
    (k E L source output : ℕ) (hk : 32 ≤ k) (p : ℕ → Polynomial ℂ)
    (s : MachineState) (hBefore : valuesEnd source E L ≤ output)
    (hd : ∀ j<E, (p j).degree<(L:WithBot ℕ)) (hv : Values s.memory source E L p)
    (hpc : s.pc=before.length) (hE : s.indices 0=E) (hL : s.indices 1=L)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ ticks t, execute (embedProgram before (arrayProgram k) after stop) ticks s=some t ∧
      (embedProgram before (arrayProgram k) after stop)[t.pc]?=some stop ∧
      ticks ≤ E*(NLAFFTClientPolynomialInterpolationExecution.interpolationClock k L+30*L+45)+19 ∧
      Coefficients t.memory output E L p ∧
      (∀ z, z<output → t.memory z=s.memory z) ∧
      (∀ z, (z<output ∨ valuesEnd output E L ≤ z) →
        (z<temporaryValues output E L ∨ endAddress k output E L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 9760 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hAt,ht,hc,hPrefix,hm,hi,hr⟩ :=
    arrayProgram_in_caller before after stop k E L source output hk s hBefore hpc hE hL hSource hOutput
  exact ⟨ticks,t,he,hAt,ht,completed_reconstruct t.memory s.memory source output E L p hd hv hc,
    hPrefix,hm,hi,hr⟩

end NLAFFTClientPolynomialArrayInterpolationReconstruct
