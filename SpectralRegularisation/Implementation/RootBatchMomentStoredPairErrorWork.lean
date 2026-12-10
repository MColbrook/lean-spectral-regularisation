module

public import SpectralRegularisation.Implementation.RootBatchMomentPairEntryWork
public import SpectralRegularisation.Implementation.RootBatchMomentRectangularErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
open scoped BigOperators
/-- The actual finite program stores an approximation to the full intended
Gram moment. Its inputs name physical source words and a measured rectangle. -/
theorem write_pair_moment_accurate {k m w : ℕ}
    (a : MachineState) (pc : a.pc=0)
    (fine : Fin m→Fin k) (coarse : Fin w→Fin k)
    (fi : Function.Injective fine) (ci : Function.Injective coarse)
    (U V : Fin k→ℂ) (u x : ℕ→ℂ) (labels positions : ℕ→ℕ)
    (inputs : PairMomentOperands a m u x labels positions)
    (G : Fin k→Fin k→ℂ) (R : Fin m→Fin w→ℂ) (ε : ℝ) (ε0 : 0≤ε)
    (hu : ∀ i,‖U i‖≤2) (hv : ∀ i,‖V i‖≤2)
    (uZero : ∀ i,(∀ j,i≠fine j) → U i=0)
    (vZero : ∀ i,(∀ j,i≠coarse j) → V i=0)
    (uWords : ∀ i : Fin m,u i.val=U (fine i))
    (eg : ∀ i j,‖R i j-G (fine i) (coarse j)‖≤2*ε)
    (hardware : ∀ i : Fin m,‖x i.val-(∑ j,R i j*V (coarse j))/8‖≤ε) :
    ∃ t f,execute writePairMoment t a=some f ∧ Halted writePairMoment f ∧
      t≤(∑ i∈Finset.range m,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*m+106 ∧
      f.indices 31=a.indices 31+4*m+2 ∧ f.indices 0=a.indices 0 ∧
      ‖NLAPolynomialDegree.readComplex f.memory (pairMomentAddress a) 0-
        (∑ i,∑ j,star (U i)*G i j*V j)‖≤128*(k:ℝ)^2*ε ∧
      (∀ z,z<a.indices 31 → z≠pairMomentAddress a → z≠pairMomentAddress a+1 → f.memory z=a.memory z) := by
  obtain ⟨t,f,ex,hf,bill,front,original,stored,frame⟩:=write_pair_moment a pc m u x labels positions inputs
  refine ⟨t,f,ex,hf,bill,front,original,?_,frame⟩
  rw [stored]
  exact natural_rectangular_moment_error fine coarse fi ci U V u x G R ε ε0 hu hv uZero vZero uWords eg hardware
#print axioms write_pair_moment_accurate
end NLARootBatch.MomentConstruction
end
