module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSSpansWork

@[expose] public section

/-! Genuine row copy separation, source-prefix safety and all remaining
allocated blocks for physical compaction and the final rectangular adjoint.
No padded square of d+r or supplied workspace span is used. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionSpans
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorFactorization
open NLALocalIterationLowNumeratorInitializationProgram NLALocalIterationLowNumeratorArenaWords
open NLALocalIterationLowNumeratorGSSpans

def blocks (d r F : ℕ) : List (ℕ×ℕ) := [
  (squareAdjBuffer d r F,2*r),(coefficientPlain d r F,2*r*r),
  (compactBasisStar d r F,2*r*d),(compactCoefficients d r F,2*r*r),
  (compactNorms d r F,r),(finalAdjBuffer d r F,2*r),(finalBasis d r F,2*d*r)]

theorem blocks_within (d r F : ℕ) : ∀ p∈blocks d r F,F <= p.1 ∧ p.1+p.2 <= F+arenaWords d r := by
  intro p hp
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor
  all_goals dsimp [squareAdjBuffer,coefficientPlain,compactBasisStar,compactCoefficients,compactNorms,finalAdjBuffer,finalBasis,
    coefficientTempStar,normalizedStar,NLALocalIterationLowNumeratorLayout.normalized,NLALocalIterationLowNumeratorLayout.residual,
    sumVector,basisPlain,transposeBuffer,NLALocalIterationLowNumeratorLayout.projection,NLALocalIterationLowNumeratorLayout.input,
    NLALocalIterationLowNumeratorLayout.norms,coefficientStar,basisStar,reserve,arenaWords]
  all_goals ring_nf <;> omega

theorem block_within (original : MachineState) (base words : ℕ)
    (h : (base,words)∈blocks (original.indices 0) (original.indices 1) (original.indices 31)) : Within original base words := by
  have hp:=blocks_within (original.indices 0) (original.indices 1) (original.indices 31) (base,words) h
  exact ⟨hp.1,by rw [factorEnd_eq];exact hp.2⟩

theorem basis_source_before_compact (d r F : ℕ) :
    basisStar d r F+2*r*d <= compactBasisStar d r F := by
  dsimp [compactBasisStar,coefficientPlain,squareAdjBuffer,coefficientTempStar,normalizedStar,
    NLALocalIterationLowNumeratorLayout.normalized,NLALocalIterationLowNumeratorLayout.residual,
    sumVector,basisPlain,transposeBuffer,NLALocalIterationLowNumeratorLayout.projection,NLALocalIterationLowNumeratorLayout.input,
    NLALocalIterationLowNumeratorLayout.norms,coefficientStar]
  ring_nf
  omega

theorem coefficient_source_before_compact (d r F : ℕ) :
    coefficientPlain d r F+2*r*r <= compactBasisStar d r F := by
  unfold compactBasisStar
  ring_nf <;> omega

theorem compact_order (d r F : ℕ) : compactBasisStar d r F <= compactCoefficients d r F ∧
    compactCoefficients d r F <= compactNorms d r F := by
  dsimp [compactNorms,compactCoefficients]
  constructor <;> omega

theorem basis_copy_separate (d r F j q : ℕ) (hj : j < r) :
    basisStar d r F+2*(j*d)+2*d <= compactBasisStar d r F+2*(q*d) := by
  have hRow:=NLALocalIterationLowAdjointGeometry.row_end d r (basisStar d r F) j hj
  have hSpan:=basis_source_before_compact d r F
  nlinarith only [hRow,hSpan,Nat.zero_le (q*d)]

theorem coefficient_copy_separate (d r F j q : ℕ) (hj : j < r) :
    coefficientPlain d r F+2*(j*r)+2*r <= compactCoefficients d r F+2*(q*r) := by
  have hRow:=NLALocalIterationLowAdjointGeometry.row_end r r (coefficientPlain d r F) j hj
  have hSpan:=coefficient_source_before_compact d r F
  have hOrder:=(compact_order d r F).1
  nlinarith only [hRow,hSpan,hOrder,Nat.zero_le (q*r)]

theorem source_flag_before_compact (d r F j : ℕ) (hj : j < r) :
    NLALocalIterationLowNumeratorLayout.norms d r F+j < compactBasisStar d r F := by
  dsimp [compactBasisStar,coefficientPlain,squareAdjBuffer,coefficientTempStar,normalizedStar,
    NLALocalIterationLowNumeratorLayout.normalized,NLALocalIterationLowNumeratorLayout.residual,
    sumVector,basisPlain,transposeBuffer,NLALocalIterationLowNumeratorLayout.projection,NLALocalIterationLowNumeratorLayout.input]
  omega

end NLALocalIterationLowNumeratorCompactionSpans
end
