module

/- Attributed source port of BatchedGeneralQPreparationSetupWork; original pinned source SHA256 6e2d336b0580b67e60842f51f3096bf9e8f7b04c0ad8c0f0075fe7aa82cf60bc. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQPreparationDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQPreparationSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientBatchedGeneralQPreparationData

def setupAssignments : List Assignment := [
  .literal 28429 0,.add 28400 0 28429,.add 28401 1 28429,
  .add 28402 15 28429,.add 28403 16 28429,.add 28404 17 28429,
  .literal 28428 1,.literal 28427 2,.literal 28426 4,
  .mul 28405 28401 28400,.mul 28405 28405 28427,.add 28406 28404 28405,
  .mul 28405 28400 28427,.add 28407 28406 28405,
  .add 28412 28400 28428,.sub 28413 28400 28428,
  .mul 28405 28412 28427,.add 28410 28407 28405,
  .mul 28405 28401 28413,.mul 28405 28405 28427,.add 28411 28410 28405,
  .mul 28405 28412 28426,.add 28411 28411 28405,
  .add 0 28401 28429,.add 1 28400 28429,
  .add 15 28403 28429,.add 16 28404 28429]

def monicAssignments : List Assignment := [
  .add 0 28400 28429,.add 15 28402 28429,.add 17 28406 28429]

def paddingAssignments : List Assignment := [
  .add 0 28400 28429,.add 1 28413 28429,
  .add 16 28406 28429,.add 17 28407 28429]

def productAssignments : List Assignment := [
  .add 0 28401 28429,.add 1 28428 28429,
  .add 2 28400 28429,.add 3 28413 28429,
  .add 15 28404 28429,.add 16 28407 28429,
  .add 17 28410 28429,.add 18 28411 28429]

structure Cached (n width qsource vsource base : ℕ) (s : MachineState) : Prop where
  order : s.indices 28400=n
  width_eq : s.indices 28401=width
  qsource_eq : s.indices 28402=qsource
  vsource_eq : s.indices 28403=vsource
  base_eq : s.indices 28404=base
  monic_eq : s.indices 28406=monicBase n width base
  padding_eq : s.indices 28407=inversePaddedBase n width base
  prepared_eq : s.indices 28410=preparedBase n width base
  arena_eq : s.indices 28411=matrixArena n width base
  keep_eq : s.indices 28413=n-1
  zero_eq : s.indices 28429=0
  one_eq : s.indices 28428=1

theorem setup_length : setupAssignments.length=27 := by decide
theorem monic_length : monicAssignments.length=3 := by decide
theorem padding_length : paddingAssignments.length=4 := by decide
theorem product_length : productAssignments.length=8 := by decide

theorem cached_transfer (n width qsource vsource base : ℕ) (s t : MachineState)
    (h : Cached n width qsource vsource base s)
    (hi : ∀ i,28400 ≤ i → t.indices i=s.indices i) : Cached n width qsource vsource base t := by
  constructor
  · exact (hi 28400 (by decide)).trans h.order
  · exact (hi 28401 (by decide)).trans h.width_eq
  · exact (hi 28402 (by decide)).trans h.qsource_eq
  · exact (hi 28403 (by decide)).trans h.vsource_eq
  · exact (hi 28404 (by decide)).trans h.base_eq
  · exact (hi 28406 (by decide)).trans h.monic_eq
  · exact (hi 28407 (by decide)).trans h.padding_eq
  · exact (hi 28410 (by decide)).trans h.prepared_eq
  · exact (hi 28411 (by decide)).trans h.arena_eq
  · exact (hi 28413 (by decide)).trans h.keep_eq
  · exact (hi 28429 (by decide)).trans h.zero_eq
  · exact (hi 28428 (by decide)).trans h.one_eq

theorem setup_values (n width qsource vsource base : ℕ) (s : MachineState)
    (hn : s.indices 0=n) (hw : s.indices 1=width)
    (hq : s.indices 15=qsource) (hv : s.indices 16=vsource) (hb : s.indices 17=base) :
    Cached n width qsource vsource base (run setupAssignments s) ∧
      (run setupAssignments s).indices 0=width ∧ (run setupAssignments s).indices 1=n ∧
      (run setupAssignments s).indices 15=vsource ∧ (run setupAssignments s).indices 16=base := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,hn,hw,hq,hv,hb,
      monicBase,inversePaddedBase,preparedBase,matrixArena,
      NLAFFTClientBatchedMonicReciprocalData.workBase,NLAFFTClientBatchedMonicReciprocalData.reversedBase,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_assoc]
  all_goals simp [setupAssignments,run,applyAssignment,destination,value,hn,hw,hq,hv,hb]

theorem setup_high (s : MachineState) (i : ℕ) (hi : 28430 ≤ i) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have h : ∀ a∈setupAssignments,destination a<28430 := by simp [setupAssignments,destination]
  have hd:=h a ha
  omega

theorem monic_values (n width qsource vsource base : ℕ) (s : MachineState)
    (h : Cached n width qsource vsource base s) :
    (run monicAssignments s).indices 0=n ∧ (run monicAssignments s).indices 15=qsource ∧
      (run monicAssignments s).indices 17=monicBase n width base := by
  simp [monicAssignments,run,applyAssignment,destination,value,h.order,h.qsource_eq,h.monic_eq,h.zero_eq]

theorem padding_values (n width qsource vsource base : ℕ) (s : MachineState)
    (h : Cached n width qsource vsource base s) :
    (run paddingAssignments s).indices 0=n ∧ (run paddingAssignments s).indices 1=n-1 ∧
      (run paddingAssignments s).indices 16=monicBase n width base ∧
      (run paddingAssignments s).indices 17=inversePaddedBase n width base := by
  simp [paddingAssignments,run,applyAssignment,destination,value,h.order,h.keep_eq,h.monic_eq,h.padding_eq,h.zero_eq]

theorem product_values (n width qsource vsource base : ℕ) (s : MachineState)
    (h : Cached n width qsource vsource base s) :
    NLAFFTClientBatchedScalarColumnProductData.Inputs (productLayout n width base) (run productAssignments s) := by
  constructor <;> simp [productAssignments,run,applyAssignment,destination,value,productLayout,
    h.order,h.width_eq,h.base_eq,h.keep_eq,h.padding_eq,h.prepared_eq,h.arena_eq,h.zero_eq,h.one_eq]

theorem setting_high (assignments : List Assignment)
    (h : assignments=monicAssignments ∨ assignments=paddingAssignments ∨ assignments=productAssignments)
    (s : MachineState) (i : ℕ) (hi : 28400 ≤ i) : (run assignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈assignments,destination a<28400 := by
    rcases h with rfl|rfl|rfl <;> simp [monicAssignments,paddingAssignments,productAssignments,destination]
  have hlt:=hd a ha
  omega

end NLAFFTClientBatchedGeneralQPreparationSetup
