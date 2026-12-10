module

public import SpectralRegularisation.Implementation.RootInitialCandidateExecutionWork

@[expose] public section

/-! Attributed physical memory bridges for the produced rank-one vectors.
Use the existing row-major square bridge and readonly SSA/prefix lemmas.
No candidate or source geometry is inferred from a scratch frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateFrames
open Matrix DeterministicSpectralRegularisation NLARootInitialCandidateMarshal
  NLALocalIterationCandidateData NLAFFTClientStoredCandidatePrefix
  NLAFFTClientCauchyDenseCanonicalData NLARootInitialReferenceController
  NLAResolventTrueVectors

theorem cofactor_state_memory (s : MachineState) :
    (cofactorState s).memory=s.memory := by
  simp only [cofactorState,NLANaturalIndexCode.run_memory]

theorem vector_state_memory (s : MachineState) :
    (vectorState s).memory=s.memory := by
  simp only [vectorState,NLANaturalIndexCode.run_memory]

theorem cofactor_source_prefix (n lambda Q F S z B tr : ℕ) (s cofactors : MachineState)
    (h : NLAFFTClientResolventCofactorPairRoot.Output 32 n 1 1 lambda Q F S z n B tr
      (cofactorState {published s with pc:=0}) cofactors) :
    Prefix B s cofactors := by
  have hm : (cofactorState {published s with pc:=0}).memory=s.memory :=
    (cofactor_state_memory _).trans (published_memory s)
  intro x hx
  exact (h.memory x (Or.inl hx)).trans (congrFun hm x)

theorem raw_square (n base : ℕ) (memory : ℕ→ℝ) :
    rawMatrix memory base n n=NLAMatrixMemoryRefinement.readMatrix memory base n := by
  ext i j
  exact (NLARootSeedDualRowsMeaning.readMatrix_entry n base memory i j).symm

theorem raw_readRect (rows cols base : ℕ) (memory : ℕ→ℝ) :
    rawMatrix memory base rows cols=NLARectangularCropRoot.readRect memory base rows cols := by
  ext i j
  simp [rawMatrix,NLARectangularCropRoot.readRect,NLAPolynomialDegree.readComplex,Nat.mul_comm]

theorem raw_source_views {n : ℕ} (s : MachineState) (D : SourceData n 1 1)
    (h : SourceWords n s D) :
    (fun i : Fin n=>NLAPolynomialDegree.readComplex s.memory (s.indices 15) i.val)=D.eigenvals ∧
      rawMatrix s.memory (s.indices 19) n n=D.X₀ ∧
      rawMatrix s.memory (s.indices 20) n n=D.W₀ ∧
      rawMatrix s.memory (s.indices 17) n 1=D.Q ∧
      rawMatrix s.memory (s.indices 17) n 1=D.S := by
  rcases h with ⟨hB,hX,hW,hNodes,hQ,hS,hF0,hF,hH,hGap⟩
  have hFlat : rawMatrix s.memory (s.indices 17) n 1=
      NLARootOldPoleOneColumn.column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17)) := by
    ext i j
    have hj : j.val=0 := by omega
    change NLAPolynomialDegree.readComplex s.memory (s.indices 17) (i.val*1+j.val)=
      NLAPolynomialDegree.readComplex s.memory (s.indices 17) i.val
    rw [hj,mul_one,add_zero]
  exact ⟨hNodes.symm,(raw_square _ _ _).trans hX.symm,
    (raw_square _ _ _).trans hW.symm,hFlat.trans hQ.symm,hFlat.trans hS.symm⟩

end NLARootInitialCandidateFrames
end
