module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionLoopWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionMathWork

@[expose] public section

/-! Exact rank and thin factor meanings of the actual completed scan.
The embedding and count are produced by execution; omitted columns are
proved zero from the actual GS squares, never assumed to be independent. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorCompactionData NLALocalIterationLowNumeratorGSData
open NLALocalIterationLowNumeratorFactorization NLALocalIterationLowNumeratorLayout

def U (original : MachineState) (q : ℕ) (s : MachineState) :
    Matrix (Fin (original.indices 0)) (Fin q) ℂ :=
  fun i t=>star (readComplex s.memory (compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31))
    (t.val*original.indices 0+i.val))

def H (original : MachineState) (q : ℕ) (s : MachineState) :
    Matrix (Fin q) (Fin (original.indices 1)) ℂ :=
  fun t j=>readComplex s.memory (compactCoefficients (original.indices 0) (original.indices 1) (original.indices 31))
    (t.val*original.indices 1+j.val)

structure Factors (original : MachineState) (q : ℕ) (current : MachineState) : Prop where
  factor : sourceMatrix original=U original q current*H original q current
  rank : columnRank (sourceMatrix original)=q
  rank_bound : q <= min (original.indices 0) (original.indices 1)
  orthogonal : ∀ j k : Fin q,j≠k → columnPairing (U original q current) j k=0
  norms_actual : ∀ t : Fin q,current.memory
    (compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+t.val)=columnSquare (U original q current) t
  norms_window : ∀ t : Fin q,(64/81:ℝ) <= current.memory
    (compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+t.val) ∧
    current.memory (compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+t.val) <= 1

theorem factors_of_complete {original input current : MachineState} {q : ℕ}
    (hGS : Invariant original (original.indices 1) input)
    (hPlain : ∀ i j : Fin (original.indices 1),readComplex input.memory
      (coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)) (i.val*original.indices 1+j.val)=
      coefficients original input i j)
    (hScan : Prefix original input (original.indices 1) q current) : Factors original q current := by
  classical
  rcases hScan.copied with ⟨f,hInj,hOrdered,hRange,hPositive,hCoverage,hBasis,hCoeff,hFlags⟩
  have hU : U original q current=NLALocalIterationLowNumeratorCompactionMath.compactBasis (basis original input) f:=by
    funext i t
    change star (readComplex current.memory _ _)=star (readComplex input.memory _ _)
    rw [hBasis t i]
  have hH : H original q current=NLALocalIterationLowNumeratorCompactionMath.compactCoefficients (coefficients original input) f:=by
    funext t j
    exact (hCoeff t j).trans (hPlain (f t) j)
  have hN (t : Fin q) : current.memory
      (compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+t.val)=flags original input (f t):=hFlags t
  have hOmitted : ∀ k : Fin (original.indices 1),(∀ t : Fin q,f t≠k) →
      ∀ i : Fin (original.indices 0),basis original input i k=0:=by
    intro k hn
    have hNot : ¬0 < flags original input k:=by
      intro hp
      obtain ⟨t,ht⟩:=hCoverage k k.isLt hp
      exact hn t ht
    have hZero : columnSquare (basis original input) k=0:=by
      rw [hGS.flags_actual k] at hNot
      exact le_antisymm (le_of_not_gt hNot) (columnSquare_nonneg _ k)
    exact (columnSquare_eq_zero_iff _ k).mp hZero
  have hFactor : sourceMatrix original=basis original input*coefficients original input:=by
    funext i j
    simpa only [Matrix.mul_apply,matApply] using congrFun (hGS.reconstruction j j.isLt) i
  have hPos : ∀ t : Fin q,0 < columnSquare (basis original input) (f t):=by
    intro t
    rw [←hGS.flags_actual (f t)]
    exact hPositive t
  have hRank:=NLALocalIterationLowNumeratorCompactionMath.compact_rank
    (sourceMatrix original) (basis original input) (coefficients original input) f hInj hOmitted
    hFactor hGS.column_span hGS.orthogonal hPos
  refine ⟨?_,hRank.1,hRank.2,?_,?_,?_⟩
  · rw [hU,hH]
    exact hFactor.trans (NLALocalIterationLowNumeratorCompactionMath.compact_mul
      (basis original input) (coefficients original input) f hInj hOmitted).symm
  · intro j k hjk
    rw [hU]
    exact hGS.orthogonal (f j) (f k) (fun he=>hjk (hInj he))
  · intro t
    rw [hN t,hGS.flags_actual (f t),hU]
    rfl
  · intro t
    rw [hN t]
    rcases hGS.flags_window (f t) with hz|hw
    · have hp:=hPositive t
      change 0 < flags original input (f t) at hp
      rw [hz] at hp
      exact False.elim (lt_irrefl 0 hp)
    · exact hw

end NLALocalIterationLowNumeratorCompactionMeaning
end
