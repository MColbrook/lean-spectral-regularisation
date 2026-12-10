module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilOutputWork

@[expose] public section

/-! Live coefficient spans and the separately retained auxiliary
conjugation table,derived from the actual child layout and frames. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation

theorem coefficient_layout (n front : ℕ) :
    front ≤ liveEnd n front ∧ coefficientBase n front+2*(n+1) ≤ liveEnd n front ∧
    NLAFFTClientReferenceCauchyPencilPairProgram.p1Base n (coefficientBase n front)+2*(n+1) ≤ liveEnd n front ∧
    NLAFFTClientReferenceCauchyPencilPairProgram.qBase n (coefficientBase n front)+2*(n+1) ≤ liveEnd n front := by
  have hF : front ≤ arena n front := by unfold arena;omega
  have hBase : arena n front ≤ coefficientBase n front :=
    NLAFFTClientReferenceCauchyPencilPairLayout.base_ge n 0 (arena n front)
  have hLive:=NLAFFTClientReferenceCauchyPencilPairLayout.live_layout n (coefficientBase n front)
  have hS:=NLAFFTClientReferenceCauchyPencilPairLayout.scratch_ge_base n (coefficientBase n front)
  dsimp only [liveEnd]
  omega

theorem returned_growth {n t : ℕ} {initial conjugated kernel : MachineState}
    (hn : initial.indices 0=n) (hc : Conjugated n initial conjugated)
    (hp : PairOutput n initial conjugated kernel t) :
    initial.indices 31 ≤ (returned kernel).indices 31 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hFront⟩:=returned_values hn hc hp
  rw [hFront]
  exact (coefficient_layout n (initial.indices 31)).1

theorem returned_conjugate_words {n t : ℕ} {initial conjugated kernel : MachineState}
    (hn : initial.indices 0=n) (hc : Conjugated n initial conjugated)
    (hp : PairOutput n initial conjugated kernel t) (i : Fin n) :
    NLAPolynomialDegree.readComplex (returned kernel).memory ((returned kernel).indices 126020) i.val=
      star (NLAPolynomialDegree.readComplex initial.memory (initial.indices 110013) i.val) := by
  obtain ⟨_,_,_,_,hY,_,_,_,_,_⟩:=returned_values hn hc hp
  rw [hY,returned_memory_eq]
  have he:=hp.frame.read_before (initial.indices 31) n i.val (by unfold arena;omega) i.isLt
  exact he.trans ((congrArg (fun m=>NLAPolynomialDegree.readComplex m (initial.indices 31) i.val)
    (paired_memory conjugated)).trans (hc.words i.val i.isLt))

end NLARootFirstIndividualPencil
end
