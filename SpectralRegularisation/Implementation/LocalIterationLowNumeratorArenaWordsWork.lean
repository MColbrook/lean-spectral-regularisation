module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSDataWork

@[expose] public section

/-! Exact zero-initializer word bounds for the later loop invariant.
All basis/coefficient/flag words lie in the physically zeroed arena;
source word preservation is a separate source-before-frontier fact. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorArenaWords
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorFactorization
open NLALocalIterationLowNumeratorInitializationProgram NLALocalIterationLowNumeratorInitializationData
open NLALocalIterationLowNumeratorGSData

theorem factorEnd_eq (original : MachineState) :
    factorEnd original=original.indices 31+arenaWords (original.indices 0) (original.indices 1) := by
  unfold factorEnd arenaWords
  ring

theorem basis_span (d r F : ℕ) : F <= basisStar d r F ∧ basisStar d r F+2*r*d <= F+arenaWords d r := by
  constructor
  · unfold basisStar reserve
    omega
  · unfold basisStar reserve arenaWords
    ring_nf
    omega

theorem coefficient_span (d r F : ℕ) : F <= coefficientStar d r F ∧
    coefficientStar d r F+2*r*r <= F+arenaWords d r := by
  constructor
  · unfold coefficientStar basisStar reserve
    omega
  · unfold coefficientStar basisStar reserve arenaWords
    ring_nf
    omega

theorem norms_span (d r F : ℕ) : F <= NLALocalIterationLowNumeratorLayout.norms d r F ∧
    NLALocalIterationLowNumeratorLayout.norms d r F+r <= F+arenaWords d r := by
  constructor
  · unfold NLALocalIterationLowNumeratorLayout.norms coefficientStar basisStar reserve
    omega
  · unfold NLALocalIterationLowNumeratorLayout.norms coefficientStar basisStar reserve arenaWords
    ring_nf
    omega

theorem initialized_complex_zero {original final : MachineState} (h : Initialized original final) (B i : ℕ)
    (hLo : original.indices 31 <= B)
    (hEnd : B+2*i+2 <= original.indices 31+arenaWords (original.indices 0) (original.indices 1)) :
    readComplex final.memory B i=0 := by
  apply Complex.ext
  · exact h.zero _ (by omega) (by omega)
  · exact h.zero _ (by omega) (by omega)

theorem initialized_basis_zero {original final : MachineState} (h : Initialized original final)
    (i : Fin (original.indices 0)) (k : Fin (original.indices 1)) : basis original final i k=0 := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=basisStar d r F
  have hEnd:=le_trans (NLAGeneralRectangularProductWords.left_end B r d k.val i.val k.isLt i.isLt) (basis_span d r F).2
  have w:=initialized_complex_zero h B (k.val*d+i.val) (basis_span d r F).1 hEnd
  change star (readComplex final.memory B (k.val*d+i.val))=0
  rw [w,star_zero]

theorem initialized_coefficients_zero {original final : MachineState} (h : Initialized original final)
    (k j : Fin (original.indices 1)) : coefficients original final k j=0 := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let H:=coefficientStar d r F
  have hEnd:=le_trans (NLAGeneralRectangularProductWords.left_end H r r j.val k.val j.isLt k.isLt) (coefficient_span d r F).2
  have w:=initialized_complex_zero h H (j.val*r+k.val) (coefficient_span d r F).1 hEnd
  change star (readComplex final.memory H (j.val*r+k.val))=0
  rw [w,star_zero]

theorem initialized_flags_zero {original final : MachineState} (h : Initialized original final)
    (k : Fin (original.indices 1)) : flags original final k=0 := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let N:=NLALocalIterationLowNumeratorLayout.norms d r F
  have hSpan:=norms_span d r F
  change final.memory (N+k.val)=0
  exact h.zero _ (by change F <= N+k.val;omega)
    (by change N+k.val < F+arenaWords d r;have hk : k.val < r:=k.isLt;omega)

theorem source_words_of_prefix (original current : MachineState)
    (hPrefix : ∀ a,a < original.indices 31 → current.memory a=original.memory a)
    (hSource : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31)
    (i : Fin (original.indices 0)) (j : Fin (original.indices 1)) :
    readComplex current.memory (original.indices 15) (i.val*original.indices 1+j.val)=sourceMatrix original i j := by
  apply NLAGeneralRectangularProductWords.read_prefix current.memory original.memory (original.indices 31)
    (original.indices 15) (i.val*original.indices 1+j.val) hPrefix
  have h:=NLAGeneralRectangularProductWords.left_end (original.indices 15) (original.indices 0) (original.indices 1)
    i.val j.val i.isLt j.isLt
  nlinarith only [h,hSource]

end NLALocalIterationLowNumeratorArenaWords
end
