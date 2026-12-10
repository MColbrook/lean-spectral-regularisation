module

public import SpectralRegularisation.Implementation.RootStoredRowDivisionDataWork

@[expose] public section

/-! Actual eight-instruction row setup and immutable row-loop cache.
The scalar is read from the actual stored factor table before scaling. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStoredRowDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree

theorem Cache.transfer {rows cols source factors row : ℕ} {s t : MachineState}
    (h : Cache rows cols source factors row s)
    (hi : ∀ i,Protected i → t.indices i=s.indices i) : Cache rows cols source factors row t :=
  ⟨⟨(hi _ (by unfold Protected;decide)).trans h.rows_eq,
      (hi _ (by unfold Protected;decide)).trans h.cols_eq,
      (hi _ (by unfold Protected;decide)).trans h.source_eq,
      (hi _ (by unfold Protected;decide)).trans h.factors_eq⟩,
    (hi _ (by unfold Protected;decide)).trans h.counter,
    (hi _ (by unfold Protected;decide)).trans h.zero,
    (hi _ (by unfold Protected;decide)).trans h.one,
    (hi _ (by unfold Protected;decide)).trans h.two⟩

theorem initial_cache {rows cols source factors : ℕ} {s : MachineState}
    (h : Inputs rows cols source factors s) :
    Cache rows cols source factors 0 (run initialAssignments s) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp [initialAssignments,run,applyAssignment,value,destination,
      h.rows_eq,h.cols_eq,h.source_eq,h.factors_eq]
  all_goals simp [initialAssignments,run,applyAssignment,value,destination]

theorem initial_prefix (rows cols source factors : ℕ) (initial : MachineState) :
    Prefix rows cols source factors 0 initial (run initialAssignments initial) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    omega
  · intro a _
    exact congrFun (run_memory initialAssignments initial) a
  · intro i hi
    apply run_index_outside
    simp [initialAssignments,destination]
    unfold Outside at hi
    omega
  · intro i _
    exact congrFun (run_reals initialAssignments initial) i

def ready (cols source factors row : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=8
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 123011 (row*cols))
        123012 (2*(row*cols))) 15 (source+2*(row*cols))) 16 cols)
        123013 (2*row)) 123014 (factors+2*row)
    registers:=Function.update (Function.update s.registers 8 (s.memory (factors+2*row))) 9 0}

theorem setup_correct {rows cols source factors row : ℕ} (s : MachineState) (hp : s.pc=0)
    (h : Cache rows cols source factors row s) :
    execute setupProgram 8 s=some (ready cols source factors row s) ∧
      Halted setupProgram (ready cols source factors row s) := by
  constructor
  · simp [execute,step,setupProgram,hp,ready,h.cols_eq,h.source_eq,h.factors_eq,
      h.counter,h.two,h.zero,Nat.mul_comm]
  · simp [Halted,setupProgram,ready]

theorem ready_index (cols source factors row : ℕ) (s : MachineState) (i : ℕ)
    (h11 : i≠123011) (h12 : i≠123012) (h13 : i≠123013) (h14 : i≠123014)
    (h15 : i≠15) (h16 : i≠16) : (ready cols source factors row s).indices i=s.indices i := by
  simp [ready,h11,h12,h13,h14,h15,h16]

theorem ready_protected (cols source factors row : ℕ) (s : MachineState) (i : ℕ)
    (hi : Protected i) : (ready cols source factors row s).indices i=s.indices i :=
  ready_index cols source factors row s i
    (by unfold Protected at hi;omega) (by unfold Protected at hi;omega)
    (by unfold Protected at hi;omega) (by unfold Protected at hi;omega)
    (by unfold Protected at hi;omega) (by unfold Protected at hi;omega)

theorem ready_outside (cols source factors row : ℕ) (s : MachineState) (i : ℕ)
    (hi : Outside i) : (ready cols source factors row s).indices i=s.indices i :=
  ready_index cols source factors row s i
    (by unfold Outside at hi;omega) (by unfold Outside at hi;omega)
    (by unfold Outside at hi;omega) (by unfold Outside at hi;omega)
    (by unfold Outside at hi;omega) (by unfold Outside at hi;omega)

theorem ready_reals (cols source factors row : ℕ) (s : MachineState) (i : ℕ) (hi : 10 ≤ i) :
    (ready cols source factors row s).registers i=s.registers i := by
  simp [ready,show i≠8 by omega,show i≠9 by omega]

theorem ready_values (cols source factors row : ℕ) (s : MachineState) :
    (ready cols source factors row s).indices 15=source+2*(row*cols) ∧
    (ready cols source factors row s).indices 16=cols ∧
    leadingValue (ready cols source factors row s)=(s.memory (factors+2*row):ℂ) := by
  refine ⟨by simp [ready],by simp [ready],?_⟩
  apply Complex.ext <;> simp [ready,leadingValue]

theorem row_slot (memory : ℕ→ℝ) (source cols row j : ℕ) :
    NLAPolynomialDegree.readComplex memory (source+2*(row*cols)) j=
      NLAPolynomialDegree.readComplex memory source (row*cols+j) := by
  apply Complex.ext <;> dsimp [NLAPolynomialDegree.readComplex] <;> congr 1 <;> ring

end NLARootStoredRowDivision
end
