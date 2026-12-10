module

/- Attributed source port of BatchedGeneralQRemainderSettingsWork; original pinned source SHA256 d95d3171ea58b87d58ad552760fcd8d49f1bfaf761097109d1b4c60cfef97f7b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderAllocationWork
public import SpectralRegularisation.Implementation.FFTClientBatchedScalarColumnProductExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQWordSubtractWork

@[expose] public section

/-! Fixed call setup for the three ordinary paddings, three one-side
polynomial products, and word subtraction. The enumerations select fixed
code, never a runtime dimension or a prepared polynomial. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderSettings
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData
open NLAFFTClientBatchedGeneralQRemainderInitial NLAFFTClientBatchedGeneralQRemainderAllocation

inductive Padding where
  | right | modulus | quotient

def paddingRows (p : Padding) (L : Layout) : ℕ :=
  match p with | .modulus => 1 | _ => L.rhs
def paddingCount (p : Padding) (L : Layout) : ℕ :=
  match p with | .right => L.n | .modulus => modulusCount L | .quotient => quotientCount L
def paddingSource (p : Padding) (L : Layout) (qbase : ℕ) : ℕ :=
  match p with | .right => L.wsource | .modulus => L.qsource | .quotient => qbase
def paddingOutput (p : Padding) (L : Layout) (qbase : ℕ) : ℕ :=
  match p with
  | .right => paddedRight L qbase
  | .modulus => paddedModulus L qbase
  | .quotient => paddedQuotient L qbase

def paddingAssignments (p : Padding) : List Assignment :=
  match p with
  | .right => [.add 0 30002 30099,.add 1 30000 30099,.add 2 30010 30099,
      .literal 3 0,.add 15 30006 30099,.add 16 30024 30099]
  | .modulus => [.literal 0 1,.add 1 30013 30099,.add 2 30010 30099,
      .literal 3 0,.add 15 30003 30099,.add 16 30025 30099]
  | .quotient => [.add 0 30002 30099,.add 1 30011 30099,.add 2 30010 30099,
      .literal 3 0,.add 15 30020 30099,.add 16 30026 30099]

inductive Product where
  | common | first | second

def productLayout (p : Product) (L : Layout) (qbase : ℕ) : NLAFFTClientBatchedScalarColumnProductData.Layout :=
  match p with
  | .common => commonLayout L qbase
  | .first => firstLayout L qbase
  | .second => secondLayout L qbase

def productAssignments (p : Product) : List Assignment :=
  match p with
  | .common => [.literal 0 1,.add 1 30001 30099,.add 2 30000 30099,.add 3 30010 30099,
      .add 15 30004 30099,.add 16 30005 30099,.add 17 30023 30099,.add 18 30030 30099]
  | .first => [.add 0 30002 30099,.literal 1 1,.add 2 30010 30099,.add 3 30010 30099,
      .add 15 30024 30099,.add 16 30023 30099,.add 17 30027 30099,.add 18 30030 30099]
  | .second => [.add 0 30002 30099,.literal 1 1,.add 2 30010 30099,.add 3 30010 30099,
      .add 15 30026 30099,.add 16 30025 30099,.add 17 30028 30099,.add 18 30030 30099]

def subtractionAssignments : List Assignment :=
  [.add 0 30022 30099,.add 15 30027 30099,.add 16 30028 30099,.add 17 30029 30099]

theorem cached_transfer (L : Layout) (qbase : ℕ) (s t : MachineState)
    (h : Cached L qbase s) (hi : ∀ i,30000 ≤ i → t.indices i=s.indices i) : Cached L qbase t := by
  refine ⟨⟨dims_transfer L s t h.toCachedDims hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact (hi _ (by decide)).trans h.qbase_eq
  · exact (hi _ (by decide)).trans h.qend_eq
  · exact (hi _ (by decide)).trans h.words_eq
  · exact (hi _ (by decide)).trans h.common_eq
  · exact (hi _ (by decide)).trans h.right_eq
  · exact (hi _ (by decide)).trans h.modulus_base_eq
  · exact (hi _ (by decide)).trans h.quotient_base_eq
  · exact (hi _ (by decide)).trans h.first_eq
  · exact (hi _ (by decide)).trans h.second_eq
  · exact (hi _ (by decide)).trans h.result_eq
  · exact (hi _ (by decide)).trans h.arena_eq

theorem settings_high (xs : List Assignment) (hx : ∀ a∈xs,destination a<30000)
    (s : MachineState) (i : ℕ) (hi : 30000 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd:=hx a ha
  omega

theorem padding_length (p : Padding) : (paddingAssignments p).length=6 := by cases p <;> decide
theorem product_length (p : Product) : (productAssignments p).length=8 := by cases p <;> decide
theorem subtraction_length : subtractionAssignments.length=4 := by decide

theorem padding_high (p : Padding) (s : MachineState) (i : ℕ) (hi : 30000 ≤ i) :
    (run (paddingAssignments p) s).indices i=s.indices i :=
  settings_high _ (by cases p <;> simp [paddingAssignments,destination]) s i hi

theorem product_high (p : Product) (s : MachineState) (i : ℕ) (hi : 30000 ≤ i) :
    (run (productAssignments p) s).indices i=s.indices i :=
  settings_high _ (by cases p <;> simp [productAssignments,destination]) s i hi

theorem subtraction_high (s : MachineState) (i : ℕ) (hi : 30000 ≤ i) :
    (run subtractionAssignments s).indices i=s.indices i :=
  settings_high _ (by simp [subtractionAssignments,destination]) s i hi

theorem padding_values (p : Padding) (L : Layout) (qbase : ℕ) (s : MachineState) (h : Cached L qbase s) :
    let t:=run (paddingAssignments p) s
    t.indices 0=paddingRows p L ∧ t.indices 1=paddingCount p L ∧ t.indices 2=count L ∧
      t.indices 3=0 ∧ t.indices 15=paddingSource p L qbase ∧ t.indices 16=paddingOutput p L qbase := by
  cases p <;> simp [paddingAssignments,paddingRows,paddingCount,paddingSource,paddingOutput,
    run,applyAssignment,destination,value,h.rhs_eq,h.n_eq,h.count_eq,h.quotient_eq,h.modulus_eq,
    h.q_eq,h.w_eq,h.qbase_eq,h.right_eq,h.modulus_base_eq,h.quotient_base_eq,h.zero_eq]

theorem product_values (p : Product) (L : Layout) (qbase : ℕ) (s : MachineState) (h : Cached L qbase s) :
    NLAFFTClientBatchedScalarColumnProductData.Inputs (productLayout p L qbase) (run (productAssignments p) s) := by
  cases p <;> constructor <;>
    simp [productAssignments,productLayout,commonLayout,firstLayout,secondLayout,run,applyAssignment,
      destination,value,h.rhs_eq,h.width_eq,h.n_eq,h.count_eq,h.u_eq,h.v_eq,h.right_eq,h.common_eq,
      h.quotient_base_eq,h.modulus_base_eq,h.first_eq,h.second_eq,h.arena_eq,h.zero_eq]

theorem subtraction_values (L : Layout) (qbase : ℕ) (s : MachineState) (h : Cached L qbase s) :
    let t:=run subtractionAssignments s
    t.indices 0=2*(L.rhs*count L) ∧ t.indices 15=firstBase L qbase ∧
      t.indices 16=secondBase L qbase ∧ t.indices 17=resultBase L qbase := by
  simp [subtractionAssignments,run,applyAssignment,destination,value,h.words_eq,h.first_eq,
    h.second_eq,h.result_eq,h.zero_eq]

end NLAFFTClientBatchedGeneralQRemainderSettings
