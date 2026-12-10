module

public import SpectralRegularisation.Implementation.QuotientProductBaseCallsWork
public import SpectralRegularisation.Implementation.QuotientPolynomialPackingCachedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBaseCached
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductBaseProgram NLAQuotientProductBaseCalls

structure Cached (N a b output temp : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 71100=N
  left_eq : s.indices 71101=a
  right_eq : s.indices 71102=b
  output_eq : s.indices 71103=output
  temp_eq : s.indices 71104=temp
  double_eq : s.indices 71105=2*N
  words_eq : s.indices 71106=4*N
  end_eq : s.indices 71107=temp+138*N
  last_eq : s.indices 71108=temp+(4*N-2)
  zero_eq : s.indices 71190=0
  one_eq : s.indices 71191=1
  two_eq : s.indices 71192=2
  space_eq : s.indices 71193=138

theorem cached_transfer (N a b output temp : ℕ) (s u : MachineState)
    (h : Cached N a b output temp s)
    (hi : ∀i,71100 ≤ i → u.indices i=s.indices i) : Cached N a b output temp u := by
  exact ⟨(hi _ (by omega)).trans h.count_eq,(hi _ (by omega)).trans h.left_eq,
    (hi _ (by omega)).trans h.right_eq,(hi _ (by omega)).trans h.output_eq,
    (hi _ (by omega)).trans h.temp_eq,(hi _ (by omega)).trans h.double_eq,
    (hi _ (by omega)).trans h.words_eq,(hi _ (by omega)).trans h.end_eq,
    (hi _ (by omega)).trans h.last_eq,(hi _ (by omega)).trans h.zero_eq,
    (hi _ (by omega)).trans h.one_eq,(hi _ (by omega)).trans h.two_eq,
    (hi _ (by omega)).trans h.space_eq⟩

theorem setup_cached (N a b output temp : ℕ) (s : MachineState)
    (hN : s.indices 71000=N) (ha : s.indices 71001=a) (hb : s.indices 71002=b)
    (ho : s.indices 71003=output) (ht : s.indices 71004=temp) :
    Cached N a b output temp (run setupAssignments s) ∧
      let u:=run setupAssignments s
      u.indices 0=N ∧ u.indices 1=N ∧ u.indices 15=a ∧ u.indices 16=b ∧
        u.indices 17=temp ∧ u.indices 18=temp+4*N := by
  have hquad : N*2*2=4*N := by ring
  constructor
  · constructor <;> simp [setupAssignments,run,applyAssignment,value,destination,hN,ha,hb,ho,ht,hquad] <;> ring
  · simp [setupAssignments,run,applyAssignment,value,destination,hN,ha,hb,ho,ht,hquad] <;> ring

theorem zero_prepared (N a b output temp : ℕ) (s : MachineState)
    (h : Cached N a b output temp s) :
    Cached N a b output temp (run zeroAssignments s) ∧
      (run zeroAssignments s).indices 0=2 ∧
      (run zeroAssignments s).indices 16=temp+(4*N-2) := by
  constructor
  · apply cached_transfer N a b output temp s _ h
    intro i hi
    apply run_index_outside
    intro x hx
    have hd : destination x < 71100 := by
      simp only [zeroAssignments,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> simp [destination]
    omega
  · simp [zeroAssignments,run,applyAssignment,value,destination,h.last_eq,h.zero_eq]

theorem copy_prepared (N a b output temp : ℕ) (s : MachineState)
    (h : Cached N a b output temp s) :
    Cached N a b output temp (run copyAssignments s) ∧
      let u:=run copyAssignments s
      u.indices 0=2*N ∧ u.indices 16=temp ∧ u.indices 17=output ∧ u.indices 20=1 := by
  constructor
  · apply cached_transfer N a b output temp s _ h
    intro i hi
    apply run_index_outside
    intro x hx
    have hd : destination x < 71100 := by
      simp only [copyAssignments,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> simp [destination]
    omega
  · simp [copyAssignments,run,applyAssignment,value,destination,h.double_eq,h.temp_eq,h.output_eq,
      h.one_eq,h.zero_eq]

theorem return_ready (N a b output temp : ℕ) (s : MachineState)
    (h : Cached N a b output temp s) :
    let u:=run returnAssignments s
    u.indices 0=2*N ∧ u.indices 15=output ∧ u.indices 16=temp+138*N ∧
      u.indices 17=temp+138*N ∧ u.indices 18=temp+138*N := by
  simp [returnAssignments,run,applyAssignment,value,destination,h.double_eq,h.output_eq,h.end_eq,h.zero_eq]

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=zeroAssignments ∨ xs=copyAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 71200 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro x hx'
  have hd : ∀x∈xs,destination x < 71200 := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [setupAssignments,zeroAssignments,copyAssignments,returnAssignments,destination]
  have hdx:=hd x hx'
  omega

theorem prepared_indices (k next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared k next xs s).indices=(run xs s).indices := by
  funext i
  rw [prepared_index]
  exact congrFun (NLAQuotientPolynomialPackingCached.run_indices_congr xs {s with pc:=0} s rfl) i

end NLAQuotientProductBaseCached
