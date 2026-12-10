module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicOutputWork
public import SpectralRegularisation.Implementation.RootSeedCharacteristicMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem table_final (inverseProgram : Program) {q R : ℕ} {s b v m : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : NLARootSeedBasisMachine.Layout s) (hD : ChainData q R s b v m pairs) :
    ∀j, j ≤ s.indices 0 →
      NLAPolynomialDegree.readComplex (finalState inverseProgram s m).memory (tableBase s) j=
        (Matrix.charpoly (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0)
          (s.indices 23) (finalState inverseProgram s m).memory)).coeff j :=by
  let f:=finalState inverseProgram s m
  have hfMem : f.memory=m.memory:=(final_fields inverseProgram s m).1
  have hSeed:=final_seed inverseProgram hL hD
  have hCandidate : NLARootSeedBasisMachine.vectorWords (s.indices 0) (coefficientBase s) f.memory=
      fun i : Fin (s.indices 0) =>
        -(Matrix.charpoly (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0)
          (s.indices 23) f.memory)).coeff i.val :=
    (coefficient_final inverseProgram hL hD).trans (seed_coefficient_vector (s := {run captureAssignments s with pc:=0}) hSeed)
  have hOld : NLARootSeedBasisMachine.vectorWords (s.indices 0) (coefficientBase s) v.memory=
      fun i : Fin (s.indices 0) =>
        -(Matrix.charpoly (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0)
          (s.indices 23) f.memory)).coeff i.val :=
    ((coefficient_preserved hD).symm.trans
      (congrArg (NLARootSeedBasisMachine.vectorWords (s.indices 0) (coefficientBase s)) hfMem.symm)).trans
        hCandidate
  intro j hj
  have hWord : NLAPolynomialDegree.readComplex f.memory (tableBase s) j=
      if j < s.indices 0 then -NLAPolynomialDegree.readComplex v.memory (coefficientBase s) j else 1 :=
    (congrArg (fun memory => NLAPolynomialDegree.readComplex memory (tableBase s) j) hfMem).trans
      (hD.monic_words j hj)
  by_cases hlt : j < s.indices 0
  · have hc:=congrFun hOld ⟨j,hlt⟩
    change NLAPolynomialDegree.readComplex v.memory (coefficientBase s) j=
      -(Matrix.charpoly (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0)
        (s.indices 23) f.memory)).coeff j at hc
    rw [if_pos hlt,hc] at hWord
    simpa only [neg_neg] using hWord
  · have heq : j=s.indices 0:=by omega
    subst j
    rw [if_neg (by omega)] at hWord
    exact hWord.trans
      (NLARootSeedCharacteristicSolve.charpoly_top_coefficient
        (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) f.memory)).symm

theorem chain_output (inverseProgram : Program) {q R : ℕ} {s b v m : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : NLARootSeedBasisMachine.Layout s) (hD : ChainData q R s b v m pairs) :
    Output q R s (finalState inverseProgram s m) pairs :=by
  obtain ⟨hfMem,hfReal,h0,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26⟩:=
    final_fields inverseProgram s m
  constructor
  · exact final_seed inverseProgram hL hD
  · exact h25
  · exact h26
  · rw [h26]
    exact table_final inverseProgram hL hD
  · intro k hk
    exact (final_high inverseProgram s m k (by omega)).trans
      ((hD.post_indices k (by omega)).trans
        ((hD.seed.indices k (by omega)).trans (capture_high s k hk)))
  · intro k hk
    exact (congrFun hfReal k).trans
      ((hD.post_reals k (by omega)).trans
        ((hD.seed.reals k hk).trans (congrFun (run_reals captureAssignments s) k)))

end NLARootSeedCharacteristicMachine
end
