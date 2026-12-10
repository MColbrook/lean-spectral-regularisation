module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorLeftWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryTransformWork

@[expose] public section

/-! Compose charged subprograms while preserving the live prefix.
Resetting the local program counter leaves the address, register and
memory components available for the following call. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLARootGeneralAuxiliaryLayout NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix
  NLAFFTClientCauchyDenseCanonicalData

theorem Step.join {p q : Program} {cost1 cost2 lo mid t u : ℕ} {s a b : MachineState}
    (hp : Step p cost1 lo s a t) (hq : Step q cost2 mid {a with pc:=0} b u) (hl : lo ≤ mid) :
    Step (sequenceProgram p q) (cost1+1+cost2) lo s (relocateState p.length b) (t+1+u) := by
  refine ⟨execute_sequence _ _ _ _ _ _ _ hp.execution hp.halted hq.execution,
    halted_sequence _ _ _ hq.halted,?_,?_,?_,?_⟩
  · have := hp.clock;have := hq.clock;omega
  · intro x hx
    exact (hq.memory x (hx.trans_le hl)).trans (hp.memory x hx)
  · intro i hi
    exact (hq.indices i hi).trans (hp.indices i hi)
  · intro i hi
    exact (hq.reals i hi).trans (hp.reals i hi)

theorem carry_matrix {p : Program} {cost lo t ptr r c : ℕ} {s f : MachineState}
    (h : Step p cost lo s f t) (live : ptr+2*r*c ≤ lo) :
    rawMatrix f.memory ptr r c=rawMatrix s.memory ptr r c := rawMatrix_prefix _ _ _ _ _ _ h.memory live

theorem carry_words {p : Program} {cost lo t : ℕ} {s f : MachineState} {g : Layout}
    {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ} {G : Matrix (Fin g.r) (Fin g.n) ℂ}
    (h : Step p cost lo s f t) (w : Words g l z Q G s) (live : Live g) (cut : g.cauchy ≤ lo) :
    Words g l z Q G {f with pc:=0} := w.transfer live (fun x hx=>h.memory x (hx.trans_le cut))

theorem carry_book {p : Program} {cost lo t : ℕ} {s f : MachineState} {g : Layout}
    (h : Step p cost lo s f t) (b : ThinBook g s) : ThinBook g {f with pc:=0} :=
  b.transfer h.indices

end NLARootGeneralGenerator
end
