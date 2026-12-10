module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterProgramWork

@[expose] public section

/-! Exact ordinary-index ABI of the fixed outer controller. Every copy,
allocation and branch flag is materialized by the finite instruction lists.
The persistent metadata at 15000 and above are separate from callee scratch. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFullGcdOuterProgram

theorem initial_values (s : MachineState) :
    let v:=run initialAssignments s
    v.indices 15040=0 ∧ v.indices 15041=1 ∧ v.indices 15042=2 ∧ v.indices 15043=8 ∧
      v.indices 15001=s.indices 2000+s.indices 2001 ∧
      v.indices 15000=2*(s.indices 2000+s.indices 2001) ∧
      v.indices 15004=s.indices 2004 ∧ v.indices 15005=1 ∧
      v.indices 15010=s.indices 2000 ∧ v.indices 15011=s.indices 2001 ∧
      v.indices 15012=s.indices 2002 ∧ v.indices 15013=s.indices 2003 ∧
      v.indices 15014=s.indices 2004+8 ∧ v.indices 1400=s.indices 2004 := by
  simp [initialAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

theorem probe_values (s : MachineState) (hz : s.indices 15040=0) :
    let v:=run probeAssignments s
    v.indices 2000=s.indices 15010 ∧ v.indices 2001=s.indices 15011 ∧
      v.indices 2002=s.indices 15012 ∧ v.indices 2003=s.indices 15013 ∧
      v.indices 2004=s.indices 15014 := by
  simp [probeAssignments,run,applyAssignment,value,destination,hz]

theorem probe_cache_values (s : MachineState) (hz : s.indices 15040=0) :
    let v:=run probeCacheAssignments s
    v.indices 15020=s.indices 0 ∧ v.indices 15021=s.indices 15 ∧
      v.indices 15022=s.indices 1 ∧ v.indices 15024=s.indices 18 ∧
      v.indices 15025=s.indices 19 ∧ v.indices 15014=s.indices 17 := by
  simp [probeCacheAssignments,run,applyAssignment,value,destination,hz]

theorem nonbase_cache_values (s : MachineState) (hz : s.indices 15040=0) :
    let v:=run nonbaseCacheAssignments s
    v.indices 15010=s.indices 0 ∧ v.indices 15011=s.indices 1 ∧
      v.indices 15012=s.indices 15 ∧ v.indices 15013=s.indices 16 ∧
      v.indices 15024=s.indices 18 ∧ v.indices 15025=s.indices 19 ∧
      v.indices 15014=s.indices 17 := by
  simp [nonbaseCacheAssignments,run,applyAssignment,value,destination,hz]

theorem join_values (s : MachineState) (hz : s.indices 15040=0) :
    let v:=run joinAssignments s
    v.indices 1500=s.indices 15000 ∧ v.indices 1600=0 ∧
      v.indices 1601=s.indices 15014 ∧ v.indices 1608=s.indices 15024 ∧
      v.indices 1609=s.indices 15025 ∧ v.indices 1522=s.indices 15004 ∧
      v.indices 1523=s.indices 15005 := by
  simp [joinAssignments,run,applyAssignment,value,destination,hz]

theorem join_cache_values (s : MachineState) (hz : s.indices 15040=0) :
    let v:=run joinCacheAssignments s
    v.indices 15004=s.indices 1608 ∧ v.indices 15005=s.indices 1609 ∧
      v.indices 15014=s.indices 1601 := by
  simp [joinCacheAssignments,run,applyAssignment,value,destination,hz]

theorem return_values (s : MachineState) (hz : s.indices 15040=0) :
    let v:=run returnAssignments s
    v.indices 0=s.indices 15020 ∧ v.indices 1=0 ∧ v.indices 15=s.indices 15021 ∧
      v.indices 16=s.indices 15004 ∧ v.indices 17=s.indices 15005 ∧
      v.indices 18=s.indices 15014 := by
  simp [returnAssignments,run,applyAssignment,value,destination,hz]

theorem assignments_large_frame (s : MachineState) (a : List Assignment)
    (ha : a∈[initialAssignments,probeAssignments,probeCacheAssignments,
      nonbaseCacheAssignments,joinAssignments,joinCacheAssignments,returnAssignments])
    (i : ℕ) (hi : 15060 ≤ i) : (run a s).indices i=s.indices i := by
  apply run_index_outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [initialAssignments,probeAssignments,probeCacheAssignments,nonbaseCacheAssignments,
      joinAssignments,joinCacheAssignments,returnAssignments,destination] <;> omega

theorem probe_index_frame (s : MachineState) (i : ℕ) (hi : 15000 ≤ i) :
    (run probeAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [probeAssignments,destination]
  omega

theorem join_index_frame (s : MachineState) (i : ℕ) (hi : 15000 ≤ i) :
    (run joinAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [joinAssignments,destination]
  omega

theorem cache_constants (s : MachineState) (a : List Assignment)
    (ha : a∈[probeCacheAssignments,nonbaseCacheAssignments,joinCacheAssignments,returnAssignments])
    (i : ℕ) (hi : 15040 ≤ i) : (run a s).indices i=s.indices i := by
  apply run_index_outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl <;>
    simp [probeCacheAssignments,nonbaseCacheAssignments,joinCacheAssignments,returnAssignments,destination] <;> omega

end NLAPolynomialFullGcdOuterArguments
end
