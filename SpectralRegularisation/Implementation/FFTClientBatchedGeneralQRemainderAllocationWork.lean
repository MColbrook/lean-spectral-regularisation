module

/- Attributed source port of BatchedGeneralQRemainderAllocationWork; original pinned source SHA256 b411bfa48e120afc25f880cf17367645246c767b7fae8c117b916566bc5989a3. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderInitialWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderPlacementWork

@[expose] public section

/-! Fixed straight-line allocation after the actual quotient call. The
quotient pointer/end are copied from that call, all remaining bases are
computed by ordinary add/multiply instructions, and no address gap is
cleared. The arena formula is the proved concrete coarse-span sum. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderAllocation
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQRemainderData NLAFFTClientBatchedGeneralQRemainderInitial

def bufferAssignments : List Assignment := [
  .add 30020 15 30099,.add 30021 16 30099,
  .mul 30022 30002 30010,.mul 30022 30022 30097,
  .add 29900 30010 30000,.add 29900 29900 30097,.mul 29900 29900 30097,.add 30023 30021 29900,
  .add 29900 30010 30000,.mul 29900 29900 30097,.add 30024 30023 29900,
  .mul 29900 30012 30097,.add 30025 30024 30022,.add 30025 30025 29900,
  .add 29900 30010 30011,.mul 29900 29900 30097,.add 30026 30025 29900,
  .add 30027 30026 30022,.add 30028 30027 30022,.add 30029 30028 30022]

def arenaAssignments : List Assignment := [
  .literal 29902 6,.literal 29903 10,.literal 29904 34,
  .mul 29900 30001 30000,.add 29900 29900 30000,.mul 29900 29900 29902,
  .mul 29901 30002 30010,.mul 29901 29901 29903,.mul 29905 30010 29904,
  .add 30030 30029 29900,.add 30030 30030 29901,.add 30030 30030 29905,
  .add 30030 30030 30004,.add 30030 30030 30005,.add 30030 30030 30023,.add 30030 30030 30023,
  .add 30030 30030 30024,.add 30030 30030 30025,.add 30030 30030 30026,
  .add 30030 30030 30027,.add 30030 30030 30028]

def dimSlots : List ℕ := [30000,30001,30002,30003,30004,30005,30006,30007,
  30010,30011,30012,30013,30099,30098,30097]

structure CachedBuffers (L : Layout) (qbase : ℕ) (s : MachineState) : Prop extends CachedDims L s where
  qbase_eq : s.indices 30020=qbase
  qend_eq : s.indices 30021=quotientEnd L qbase
  words_eq : s.indices 30022=2*(L.rhs*count L)
  common_eq : s.indices 30023=commonBase L qbase
  right_eq : s.indices 30024=paddedRight L qbase
  modulus_base_eq : s.indices 30025=paddedModulus L qbase
  quotient_base_eq : s.indices 30026=paddedQuotient L qbase
  first_eq : s.indices 30027=firstBase L qbase
  second_eq : s.indices 30028=secondBase L qbase
  result_eq : s.indices 30029=resultBase L qbase

structure Cached (L : Layout) (qbase : ℕ) (s : MachineState) : Prop extends CachedBuffers L qbase s where
  arena_eq : s.indices 30030=arena L qbase

theorem buffer_length : bufferAssignments.length=20 := by decide
theorem arena_length : arenaAssignments.length=21 := by decide

theorem dims_of_run (xs : List Assignment)
    (hx : ∀ a∈xs,destination a∉dimSlots) (L : Layout) (s : MachineState) (h : CachedDims L s) :
    CachedDims L (run xs s) := by
  have hi : ∀ i∈dimSlots,(run xs s).indices i=s.indices i := by
    intro i hmem
    apply run_index_outside
    intro a ha he
    apply hx a ha
    simpa only [←he] using hmem
  constructor
  · exact (hi _ (by simp [dimSlots])).trans h.n_eq
  · exact (hi _ (by simp [dimSlots])).trans h.width_eq
  · exact (hi _ (by simp [dimSlots])).trans h.rhs_eq
  · exact (hi _ (by simp [dimSlots])).trans h.q_eq
  · exact (hi _ (by simp [dimSlots])).trans h.u_eq
  · exact (hi _ (by simp [dimSlots])).trans h.v_eq
  · exact (hi _ (by simp [dimSlots])).trans h.w_eq
  · exact (hi _ (by simp [dimSlots])).trans h.base_eq
  · exact (hi _ (by simp [dimSlots])).trans h.count_eq
  · exact (hi _ (by simp [dimSlots])).trans h.quotient_eq
  · exact (hi _ (by simp [dimSlots])).trans h.plus_eq
  · exact (hi _ (by simp [dimSlots])).trans h.modulus_eq
  · exact (hi _ (by simp [dimSlots])).trans h.zero_eq
  · exact (hi _ (by simp [dimSlots])).trans h.one_eq
  · exact (hi _ (by simp [dimSlots])).trans h.two_eq

theorem buffer_values (L : Layout) (qbase : ℕ) (s : MachineState) (h : CachedDims L s)
    (h15 : s.indices 15=qbase) (h16 : s.indices 16=quotientEnd L qbase) :
    CachedBuffers L qbase (run bufferAssignments s) := by
  have hd:=dims_of_run bufferAssignments (by simp [bufferAssignments,destination,dimSlots]) L s h
  refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [bufferAssignments,run,applyAssignment,destination,value,
    h.n_eq,h.width_eq,h.rhs_eq,h.count_eq,h.quotient_eq,h.plus_eq,h.zero_eq,h.two_eq,h15,h16,
    commonBase,paddedRight,paddedModulus,paddedQuotient,firstBase,secondBase,resultBase,
    Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] <;> ring

theorem buffers_after_arena (L : Layout) (qbase : ℕ) (s : MachineState) (h : CachedBuffers L qbase s) :
    CachedBuffers L qbase (run arenaAssignments s) := by
  have hd:=dims_of_run arenaAssignments (by simp [arenaAssignments,destination,dimSlots]) L s h.toCachedDims
  have hi : ∀ i∈([30020,30021,30022,30023,30024,30025,30026,30027,30028,30029]:List ℕ),
      (run arenaAssignments s).indices i=s.indices i := by
    intro i hm
    apply run_index_outside
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    have hd : ∀ a∈arenaAssignments,destination a∈[29900,29901,29902,29903,29904,29905,30030] :=
      by simp [arenaAssignments,destination]
    have hh:=hd a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    omega
  refine ⟨hd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hi _ (by simp)).trans h.qbase_eq
  · exact (hi _ (by simp)).trans h.qend_eq
  · exact (hi _ (by simp)).trans h.words_eq
  · exact (hi _ (by simp)).trans h.common_eq
  · exact (hi _ (by simp)).trans h.right_eq
  · exact (hi _ (by simp)).trans h.modulus_base_eq
  · exact (hi _ (by simp)).trans h.quotient_base_eq
  · exact (hi _ (by simp)).trans h.first_eq
  · exact (hi _ (by simp)).trans h.second_eq
  · exact (hi _ (by simp)).trans h.result_eq

theorem arena_values (L : Layout) (qbase : ℕ) (s : MachineState) (h : CachedBuffers L qbase s) :
    Cached L qbase (run arenaAssignments s) := by
  refine ⟨buffers_after_arena L qbase s h,?_⟩
  rw [NLAFFTClientBatchedGeneralQRemainderPlacement.arena_formula]
  simp [arenaAssignments,run,applyAssignment,destination,value,h.n_eq,h.width_eq,h.rhs_eq,
    h.count_eq,h.u_eq,h.v_eq,h.common_eq,h.right_eq,h.modulus_base_eq,h.quotient_base_eq,
    h.first_eq,h.second_eq,h.result_eq] <;> ring

theorem allocation_high (xs : List Assignment) (hx : xs=bufferAssignments ∨ xs=arenaAssignments)
    (s : MachineState) (i : ℕ) (hi : 30200 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈xs,destination a<30200 := by
    rcases hx with rfl|rfl <;> simp [bufferAssignments,arenaAssignments,destination]
  have h:=hd a ha
  omega

end NLAFFTClientBatchedGeneralQRemainderAllocation
