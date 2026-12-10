module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorArenaWordsWork

@[expose] public section

/-! Every write region used by the GS body is inside its one actually
allocated arena. These are derived Nat bounds, including zero rectangles;
no caller supplies a workspace span or allocation oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSSpans
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorFactorization
open NLALocalIterationLowNumeratorInitializationProgram NLALocalIterationLowNumeratorArenaWords

def blocks (d r F : ℕ) : List (ℕ×ℕ) := [
  (basisStar d r F,2*r*d),(coefficientStar d r F,2*r*r),
  (NLALocalIterationLowNumeratorLayout.norms d r F,r),
  (NLALocalIterationLowNumeratorLayout.input d r F,2*d),
  (NLALocalIterationLowNumeratorLayout.projection d r F,2*r),
  (transposeBuffer d r F,2*r),(basisPlain d r F,2*r*d),(sumVector d r F,2*d),
  (NLALocalIterationLowNumeratorLayout.residual d r F,2*d),
  (NLALocalIterationLowNumeratorLayout.normalized d r F,2*d),
  (normalizedStar d r F,2*d),(coefficientTempStar d r F,2*r)]

def Within (original : MachineState) (base words : ℕ) : Prop :=
  original.indices 31 <= base ∧ base+words <= factorEnd original

theorem blocks_within (d r F : ℕ) : ∀ p∈blocks d r F,F <= p.1 ∧ p.1+p.2 <= F+arenaWords d r := by
  intro p hp
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor
  all_goals dsimp [basisStar,coefficientStar,NLALocalIterationLowNumeratorLayout.norms,
    NLALocalIterationLowNumeratorLayout.input,NLALocalIterationLowNumeratorLayout.projection,
    transposeBuffer,basisPlain,sumVector,NLALocalIterationLowNumeratorLayout.residual,
    NLALocalIterationLowNumeratorLayout.normalized,normalizedStar,coefficientTempStar,reserve,arenaWords]
  all_goals ring_nf <;> omega

theorem block_within (original : MachineState) (base words : ℕ)
    (h : (base,words)∈blocks (original.indices 0) (original.indices 1) (original.indices 31)) :
    Within original base words := by
  have hp:=blocks_within (original.indices 0) (original.indices 1) (original.indices 31) (base,words) h
  exact ⟨hp.1,by rw [factorEnd_eq];exact hp.2⟩

theorem outside_span {original : MachineState} {base words a : ℕ} (h : Within original base words)
    (ha : a < original.indices 31 ∨ factorEnd original <= a) : a < base ∨ base+words <= a := by
  unfold Within at h
  omega

theorem outside_point {original : MachineState} {base words a i : ℕ} (h : Within original base words)
    (ha : a < original.indices 31 ∨ factorEnd original <= a) (hi : i < words) : a≠base+i := by
  unfold Within at h
  omega

theorem within_row {original : MachineState} {base rows width j : ℕ}
    (h : Within original base (2*rows*width)) (hj : j < rows) :
    Within original (base+2*(j*width)) (2*width) := by
  have hr:=NLALocalIterationLowAdjointGeometry.row_end width rows base j hj
  unfold Within at *
  constructor
  · omega
  · nlinarith only [h.2,hr]

end NLALocalIterationLowNumeratorGSSpans
end
