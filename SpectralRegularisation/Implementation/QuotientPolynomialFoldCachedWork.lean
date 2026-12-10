module

public import SpectralRegularisation.Implementation.QuotientPolynomialFoldCallsWork
public import SpectralRegularisation.Implementation.QuotientPolynomialPackingCachedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldCached
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientPolynomialFoldProgram NLAQuotientPolynomialFoldCalls

structure Cached (L D source output q : ℕ) (s : MachineState) : Prop where
  length_eq : s.indices 67100=L
  dim_eq : s.indices 67101=D
  source_eq : s.indices 67102=source
  output_eq : s.indices 67103=output
  counter_eq : s.indices 67104=q
  sourceCursor_eq : s.indices 67105=source+q*(4*D)
  outputCursor_eq : s.indices 67106=output+q*(2*D)
  count_eq : s.indices 67107=2*D
  sourceStride_eq : s.indices 67108=4*D
  span_eq : s.indices 67109=2*L*D
  end_eq : s.indices 67110=output+2*L*D
  zero_eq : s.indices 67190=0
  one_eq : s.indices 67191=1
  two_eq : s.indices 67192=2

theorem cached_transfer (L D source output q : ℕ) (s u : MachineState)
    (h : Cached L D source output q s)
    (hi : ∀i,67100 ≤ i → u.indices i=s.indices i) : Cached L D source output q u := by
  exact ⟨(hi _ (by omega)).trans h.length_eq,(hi _ (by omega)).trans h.dim_eq,
    (hi _ (by omega)).trans h.source_eq,(hi _ (by omega)).trans h.output_eq,
    (hi _ (by omega)).trans h.counter_eq,(hi _ (by omega)).trans h.sourceCursor_eq,
    (hi _ (by omega)).trans h.outputCursor_eq,(hi _ (by omega)).trans h.count_eq,
    (hi _ (by omega)).trans h.sourceStride_eq,(hi _ (by omega)).trans h.span_eq,
    (hi _ (by omega)).trans h.end_eq,(hi _ (by omega)).trans h.zero_eq,
    (hi _ (by omega)).trans h.one_eq,(hi _ (by omega)).trans h.two_eq⟩

theorem setup_cached (L D source output : ℕ) (s : MachineState)
    (hL : s.indices 67000=L) (hD : s.indices 67001=D)
    (hs : s.indices 67002=source) (ho : s.indices 67003=output) :
    Cached L D source output 0 (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,value,destination,hL,hD,hs,ho] <;> ring

theorem row_prepared (L D source output q : ℕ) (s : MachineState)
    (h : Cached L D source output q s) :
    Cached L D source output q (run rowAssignments s) ∧
      let u:=run rowAssignments s
      u.indices 0=2*D ∧ u.indices 15=source+q*(4*D) ∧
        u.indices 16=source+q*(4*D)+2*D ∧ u.indices 17=output+q*(2*D) := by
  constructor
  · apply cached_transfer L D source output q s _ h
    intro i hi
    apply run_index_outside
    intro a ha
    have hd : destination a < 67100 := by
      simp only [rowAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl <;> simp [destination]
    omega
  · simp [rowAssignments,run,applyAssignment,value,destination,h.count_eq,
      h.sourceCursor_eq,h.outputCursor_eq,h.zero_eq]

theorem advance_cached (L D source output q : ℕ) (s : MachineState)
    (h : Cached L D source output q s) :
    Cached L D source output (q+1)
      (countedLoopBump (run advanceAssignments s) 67104 67191 (address 1)) := by
  constructor <;> simp [countedLoopBump,advanceAssignments,run,applyAssignment,value,destination,
    h.length_eq,h.dim_eq,h.source_eq,h.output_eq,h.counter_eq,h.sourceCursor_eq,h.outputCursor_eq,
    h.count_eq,h.sourceStride_eq,h.span_eq,h.end_eq,h.zero_eq,h.one_eq,h.two_eq] <;> ring

theorem return_ready (L D source output q : ℕ) (s : MachineState)
    (h : Cached L D source output q s) :
    let u:=run returnAssignments s
    u.indices 0=L ∧ u.indices 1=D ∧ u.indices 15=output ∧
      u.indices 16=output+2*L*D ∧ u.indices 17=output+2*L*D ∧ u.indices 18=output+2*L*D := by
  simp [returnAssignments,run,applyAssignment,value,destination,h.length_eq,h.dim_eq,
    h.output_eq,h.end_eq,h.zero_eq]

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=rowAssignments ∨ xs=advanceAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 67200 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀a∈xs,destination a < 67200 := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [setupAssignments,rowAssignments,advanceAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem prepared_indices (k next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared k next xs s).indices=(run xs s).indices := by
  funext i
  rw [prepared_index]
  exact congrFun (NLAQuotientPolynomialPackingCached.run_indices_congr xs {s with pc:=0} s rfl) i

end NLAQuotientPolynomialFoldCached
