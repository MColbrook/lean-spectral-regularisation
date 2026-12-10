module

public import SpectralRegularisation.Implementation.RootInitialCandidateFramesWork
public import SpectralRegularisation.Implementation.FFTClientResolventStoredSourceSmallWork

@[expose] public section

/-! Memory views for a general-rank adoption. The pair kernel computes the
adjoint of the stored S. Its persistent prefix transports the other original
factors and reference eigenbasis to the selected-cofactor state. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix

structure Stored {n r s : ℕ} (D : SourceData n r s)
    (lambda Q F S X W : ℕ) (a : MachineState) : Prop where
  nodes : vectorWords n a.memory lambda=D.eigenvals
  q : rawMatrix a.memory Q n r=D.Q
  f : rawMatrix a.memory F r s=D.F
  leftFactor : rawMatrix a.memory S n s=D.S
  x : rawMatrix a.memory X n n=D.X₀
  w : rawMatrix a.memory W n n=D.W₀

structure Live (n r s lambda Q F S query X W B : ℕ) : Prop where
  nodes : lambda+2*n ≤ B
  q : Q+2*n*r ≤ B
  f : F+2*r*s ≤ B
  leftFactor : S+2*n*s ≤ B
  query : query+2*n ≤ B
  x : X+2*n*n ≤ B
  w : W+2*n*n ≤ B

theorem source_views {n r s lambda Q F S query X W B ticks : ℕ} (D : SourceData n r s)
    {initial final : MachineState} (h : Stored D lambda Q F S X W initial)
    (live : Live n r s lambda Q F S query X W B)
    (stage : NLAFFTClientResolventCofactorPairRoot.Output 32 n r s lambda Q F S query n B ticks initial final) :
    SourceWords D lambda Q F B final.memory ∧
      vectorWords n final.memory query=vectorWords n initial.memory query ∧
      rawMatrix final.memory X n n=D.X₀ ∧ rawMatrix final.memory W n n=D.W₀ := by
  have hPrefix : Prefix B initial final := fun i hi=>stage.memory i (Or.inl hi)
  have hsh : rawMatrix final.memory B s n=D.Sᴴ := by
    rw [NLARootInitialCandidateFrames.raw_readRect,stage.adjoint,←NLARootInitialCandidateFrames.raw_readRect,h.leftFactor]
  refine ⟨⟨(nodeVector_prefix _ _ _ _ _ hPrefix live.nodes).trans h.nodes,
    (rawMatrix_prefix _ _ _ _ _ _ hPrefix live.q).trans h.q,
    (rawMatrix_prefix _ _ _ _ _ _ hPrefix live.f).trans h.f,hsh⟩,
    nodeVector_prefix _ _ _ _ _ hPrefix live.query,
    (rawMatrix_prefix _ _ _ _ _ _ hPrefix live.x).trans h.x,
    (rawMatrix_prefix _ _ _ _ _ _ hPrefix live.w).trans h.w⟩

theorem source_state_memory {n r s lambda Q F S X W : ℕ} {D : SourceData n r s}
    {a b : MachineState} (h : Stored D lambda Q F S X W a) (hm : b.memory=a.memory) :
    Stored D lambda Q F S X W b := by
  constructor <;> rw [hm]
  · exact h.nodes
  · exact h.q
  · exact h.f
  · exact h.leftFactor
  · exact h.x
  · exact h.w
end NLARootGeneralCandidate
end
