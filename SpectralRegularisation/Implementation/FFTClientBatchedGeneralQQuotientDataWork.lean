module

/- Attributed source port of BatchedGeneralQQuotientDataWork; original pinned source SHA256 fcca71807847a76962a57dc0df8b4688cdedf5fdccd50ed18b694bf85974ff63. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationExecutionWork

@[expose] public section

/-! Persistent reversed U/W rows precede monic-Q preparation. The lift
reuses its dead scratch at the computed matrix arena, while every live
source lies below that arena. No bound on the end of an arbitrary trace is
used to choose an address. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQQuotientData

structure Layout where
  n : ℕ
  width : ℕ
  rhs : ℕ
  qsource : ℕ
  usource : ℕ
  vsource : ℕ
  wsource : ℕ
  base : ℕ

def reversedRight (L : Layout) : ℕ:=L.base+2*(L.width*L.n)
def preparationBase (L : Layout) : ℕ:=reversedRight L+2*(L.rhs*L.n)
def liftLayout (L : Layout) : NLAFFTClientBatchedGeneralQLiftData.Layout :=
  { n:=L.n,width:=L.width,rhs:=L.rhs,weights:=L.base,
    left:=NLAFFTClientBatchedGeneralQPreparationData.preparedBase L.n L.width (preparationBase L),
    right:=reversedRight L,
    base:=NLAFFTClientBatchedGeneralQPreparationData.matrixArena L.n L.width (preparationBase L) }

theorem base_before_right (L : Layout) : L.base ≤ reversedRight L := by
  dsimp only [reversedRight]
  omega

theorem right_before_preparation (L : Layout) : reversedRight L ≤ preparationBase L := by
  dsimp only [preparationBase]
  omega

theorem base_before_preparation (L : Layout) : L.base ≤ preparationBase L :=
  (base_before_right L).trans (right_before_preparation L)

theorem preparation_before_lift (L : Layout) : preparationBase L ≤ (liftLayout L).base := by
  dsimp only [liftLayout,NLAFFTClientBatchedGeneralQPreparationData.matrixArena,
    NLAFFTClientBatchedGeneralQPreparationData.preparedBase,NLAFFTClientBatchedMonicReciprocalData.workBase,
    NLAFFTClientBatchedMonicReciprocalData.reversedBase,
    NLAFFTClientBatchedGeneralQPreparationData.monicBase]
  omega

theorem base_before_lift (L : Layout) : L.base ≤ (liftLayout L).base :=
  (base_before_preparation L).trans (preparation_before_lift L)

theorem lift_storage (L : Layout) :
    (liftLayout L).weights+2*((liftLayout L).width*(liftLayout L).n) ≤ (liftLayout L).base ∧
    (liftLayout L).left+2*((liftLayout L).width*((liftLayout L).n-1)) ≤ (liftLayout L).base ∧
    (liftLayout L).right+2*((liftLayout L).rhs*(liftLayout L).n) ≤ (liftLayout L).base := by
  refine ⟨?_,?_,?_⟩
  · change reversedRight L ≤ (liftLayout L).base
    exact (right_before_preparation L).trans (preparation_before_lift L)
  · dsimp only [liftLayout,NLAFFTClientBatchedGeneralQPreparationData.matrixArena]
    omega
  · change preparationBase L ≤ (liftLayout L).base
    exact preparation_before_lift L

end NLAFFTClientBatchedGeneralQQuotientData
