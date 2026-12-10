module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryLayoutWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateAuxiliaryUnitWork

@[expose] public section

/-! Physical words used by the three auxiliary products. The first
product begins above all of these tables. Prefix preservation therefore
carries the same semantic inputs through each multiplication. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open Matrix DeterministicSpectralRegularisation NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientResolventStoredSourceData NLAStructuredCorrection NLAAuxiliaryCauchyNodes
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix

structure Words (g : Layout) (l z : Fin g.n → ℂ)
    (Q : Matrix (Fin g.n) (Fin g.r) ℂ) (G : Matrix (Fin g.r) (Fin g.n) ℂ)
    (s : MachineState) : Prop where
  lambda : vectorWords g.n s.memory g.lambda=l
  query : vectorWords g.n s.memory g.query=z
  leftNodes : vectorWords g.n s.memory g.front=shiftedNodes 8
  rightNodes : vectorWords g.n s.memory g.right=shiftedNodes 12
  columnOnes : rawMatrix s.memory g.ones g.n 1=onesColumn g.n
  rowOnes : rawMatrix s.memory g.ones 1 g.n=onesRow g.n
  negative : rawMatrix s.memory g.negative g.n g.r= -Q
  generator : rawMatrix s.memory g.gen g.r g.n=G
  identity : rawMatrix s.memory g.identity g.n g.n=1

theorem Words.transfer {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} {s f : MachineState} (h : Words g l z Q G s)
    (live : Live g) (preserve : Prefix g.cauchy s f) : Words g l z Q G f := by
  rcases live with ⟨hl,hz,hq,hg⟩
  have vec (p : ℕ) (hp : p+2*g.n ≤ g.cauchy) :
      vectorWords g.n f.memory p=vectorWords g.n s.memory p := nodeVector_prefix _ _ _ _ _ preserve hp
  have mat (p i j : ℕ) (hp : p+2*i*j ≤ g.cauchy) :
      rawMatrix f.memory p i j=rawMatrix s.memory p i j := rawMatrix_prefix _ _ _ _ _ _ preserve hp
  refine ⟨(vec _ ?_).trans h.lambda,(vec _ ?_).trans h.query,(vec _ ?_).trans h.leftNodes,
    (vec _ ?_).trans h.rightNodes,(mat _ _ _ ?_).trans h.columnOnes,(mat _ _ _ ?_).trans h.rowOnes,
    (mat _ _ _ ?_).trans h.negative,(mat _ _ _ ?_).trans h.generator,(mat _ _ _ ?_).trans h.identity⟩ <;>
    simp only [Layout.cauchy,Layout.spare,Layout.identity,Layout.negative,Layout.ones,Layout.right,
      Nat.mul_one,Nat.one_mul] <;> omega

structure Guards {n : ℕ} (l z : Fin n → ℂ) : Prop where
  oldSimple : Function.Injective l
  querySimple : Function.Injective z
  apart : ∀ i j, z j≠l i
  referenceNorm : ∀ i, ‖l i‖ ≤ 2
  queryNorm : ∀ i, ‖z i‖ ≤ 3

theorem guards_from_accuracy {n r s : ℕ} (D : NLAResolventTrueVectors.SourceData n r s)
    (z : Fin n → ℂ) (oldSimple : Function.Injective D.eigenvals)
    (hz : ∀ j, ‖z j-D.μ j‖ ≤ D.H⁻¹^(60*n)) : Guards D.eigenvals z := by
  refine ⟨oldSimple,NLASourceDiagonalisationAccuracy.source_queries_injective D z hz,?_,
    D.referenceNorm,NLARootGeneralCandidate.query_norm_le_three D z hz⟩
  intro i j
  apply NLAResolventVectorAccuracy.source_disk_away D j
  exact (hz j).trans (NLAResolventCofactorSelection.source_root_accuracy_mem_disk
    (by have:=D.dimension;omega) D.H D.H_large)

end NLARootGeneralAuxiliaryLayout
end
