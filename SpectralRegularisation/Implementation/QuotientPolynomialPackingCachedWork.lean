module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingCached
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientPolynomialPackingProgram NLAQuotientPolynomialPackingCalls

structure Cached (m b source output q : ℕ) (s : MachineState) : Prop where
  rows_eq : s.indices 66100=m
  width_eq : s.indices 66101=b
  source_eq : s.indices 66102=source
  output_eq : s.indices 66103=output
  counter_eq : s.indices 66104=q
  sourceCursor_eq : s.indices 66105=source+q*(2*b)
  outputCursor_eq : s.indices 66106=output+q*(4*b)
  sourceWords_eq : s.indices 66107=2*b
  rowWords_eq : s.indices 66108=4*b
  length_eq : s.indices 66109=2*m
  span_eq : s.indices 66110=8*m*b
  end_eq : s.indices 66111=output+8*m*b
  zero_eq : s.indices 66190=0
  one_eq : s.indices 66191=1
  two_eq : s.indices 66192=2

theorem cached_transfer (m b source output q : ℕ) (s u : MachineState)
    (h : Cached m b source output q s)
    (hi : ∀i,66100 ≤ i → u.indices i=s.indices i) : Cached m b source output q u := by
  exact ⟨(hi _ (by omega)).trans h.rows_eq,(hi _ (by omega)).trans h.width_eq,
    (hi _ (by omega)).trans h.source_eq,(hi _ (by omega)).trans h.output_eq,
    (hi _ (by omega)).trans h.counter_eq,(hi _ (by omega)).trans h.sourceCursor_eq,
    (hi _ (by omega)).trans h.outputCursor_eq,(hi _ (by omega)).trans h.sourceWords_eq,
    (hi _ (by omega)).trans h.rowWords_eq,(hi _ (by omega)).trans h.length_eq,
    (hi _ (by omega)).trans h.span_eq,(hi _ (by omega)).trans h.end_eq,
    (hi _ (by omega)).trans h.zero_eq,(hi _ (by omega)).trans h.one_eq,
    (hi _ (by omega)).trans h.two_eq⟩

theorem setup_cached (m b source output : ℕ) (s : MachineState)
    (hm : s.indices 66000=m) (hb : s.indices 66001=b)
    (hs : s.indices 66002=source) (ho : s.indices 66003=output) :
    Cached m b source output 0 (run setupAssignments s) ∧
      (run setupAssignments s).indices 0=8*m*b ∧
      (run setupAssignments s).indices 16=output := by
  constructor
  · constructor <;> simp [setupAssignments,run,applyAssignment,value,destination,hm,hb,hs,ho] <;> ring
  · constructor <;> simp [setupAssignments,run,applyAssignment,value,destination,hm,hb,hs,ho] <;> ring

theorem row_prepared (m b source output q : ℕ) (s : MachineState)
    (h : Cached m b source output q s) :
    Cached m b source output q (run rowAssignments s) ∧
      let u:=run rowAssignments s
      u.indices 0=b ∧ u.indices 16=source+q*(2*b) ∧
        u.indices 17=output+q*(4*b) ∧ u.indices 20=1 := by
  constructor
  · apply cached_transfer m b source output q s _ h
    intro i hi
    apply run_index_outside
    intro a ha
    have hd : destination a < 66100 := by
      simp only [rowAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl <;> simp [destination]
    omega
  · simp [rowAssignments,run,applyAssignment,value,destination,h.width_eq,
      h.sourceCursor_eq,h.outputCursor_eq,h.zero_eq,h.one_eq]

theorem advance_cached (m b source output q : ℕ) (s : MachineState)
    (h : Cached m b source output q s) :
    Cached m b source output (q+1)
      (countedLoopBump (run advanceAssignments s) 66104 66191 (address 2)) := by
  constructor <;> simp [countedLoopBump,advanceAssignments,run,applyAssignment,value,destination,
    h.rows_eq,h.width_eq,h.source_eq,h.output_eq,h.counter_eq,h.sourceCursor_eq,h.outputCursor_eq,
    h.sourceWords_eq,h.rowWords_eq,h.length_eq,h.span_eq,h.end_eq,h.zero_eq,h.one_eq,h.two_eq] <;> ring

theorem return_ready (m b source output q : ℕ) (s : MachineState)
    (h : Cached m b source output q s) :
    let u:=run returnAssignments s
    u.indices 0=2*m ∧ u.indices 1=2*b ∧ u.indices 15=output ∧
      u.indices 16=output+8*m*b ∧ u.indices 17=output+8*m*b ∧ u.indices 18=output+8*m*b := by
  simp [returnAssignments,run,applyAssignment,value,destination,h.length_eq,h.sourceWords_eq,
    h.output_eq,h.end_eq,h.zero_eq]

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=rowAssignments ∨ xs=advanceAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 66200 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀a∈xs,destination a < 66200 := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [setupAssignments,rowAssignments,advanceAssignments,returnAssignments,destination]
  have hda:=hd a ha
  omega

theorem run_indices_congr (xs : List Assignment) (s u : MachineState) (h : s.indices=u.indices) :
    (run xs s).indices=(run xs u).indices := by
  induction xs generalizing s u with
  | nil => exact h
  | cons a tail ih =>
      apply ih
      change Function.update s.indices (destination a) (value a s.indices)=
        Function.update u.indices (destination a) (value a u.indices)
      rw [h]

theorem prepared_indices (k next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared k next xs s).indices=(run xs s).indices := by
  funext i
  rw [prepared_index]
  exact congrFun (run_indices_congr xs {s with pc:=0} s rfl) i

end NLAQuotientPolynomialPackingCached
