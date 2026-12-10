module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorNormalizeCallsWork

@[expose] public section

/-! Nine actual instructions publish the recomputed REAL square flag and
the produced real normalization divisor into the current coefficient slot.
All other coefficient slots and metadata are preserved explicitly. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorNormalizeStore
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorNormalizeProgram
open NLALocalIterationLowNumeratorInitializationData

def ready (N P j : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=9
    indices:=Function.update (Function.update (Function.update s.indices 119042 (N+j))
      119043 (P+2*j)) 119044 (P+2*j+1)
    registers:=Function.update (Function.update s.registers 80 (s.registers 70*s.registers 78)) 82 0
    memory:=Function.update (Function.update (Function.update s.memory (N+j) (s.registers 64))
      (P+2*j) (s.registers 70*s.registers 78)) (P+2*j+1) 0}

theorem store_correct {original s : MachineState} {j q : ℕ} (hp : s.pc=0) (h : Core original j q s) :
    execute storeProgram 9 s=some (ready
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31))
      (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) j s) ∧
    Halted storeProgram (ready
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31))
      (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) j s) := by
  constructor
  · simp [execute,step,storeProgram,ready,hp,h.norms,h.projection,h.column,h.two,h.one,Nat.mul_comm,Nat.add_assoc]
  · simp [Halted,storeProgram,ready]

theorem protected_store_scratch (i : ℕ) (h : Protected i) : i≠119042 ∧ i≠119043 ∧ i≠119044 := by
  unfold Protected SavedIndex LayoutIndex at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem ready_index (N P j : ℕ) (s : MachineState) (i : ℕ)
    (h0 : i≠119042) (h1 : i≠119043) (h2 : i≠119044) :
    (ready N P j s).indices i=s.indices i := by simp [ready,h0,h1,h2]

theorem ready_core {original s : MachineState} {j q : ℕ} (N P : ℕ) (h : Core original j q s) :
    Core original j q (ready N P j s) :=
  h.transfer (fun i hi=>ready_index N P j s i (protected_store_scratch i hi).1
    (protected_store_scratch i hi).2.1 (protected_store_scratch i hi).2.2)

theorem ready_outside (N P j : ℕ) (s : MachineState) (i : ℕ) (hi : Outside i) :
    (ready N P j s).indices i=s.indices i :=
  ready_index N P j s i (by unfold Outside at hi;omega) (by unfold Outside at hi;omega) (by unfold Outside at hi;omega)

theorem ready_reals (N P j : ℕ) (s : MachineState) (i : ℕ) (hi : 83 <= i) :
    (ready N P j s).registers i=s.registers i := by
  simp [ready,show i≠80 by omega,show i≠82 by omega]

theorem ready_scalars (N P j : ℕ) (s : MachineState) :
    (ready N P j s).registers 64=s.registers 64 ∧
    (ready N P j s).registers 70=s.registers 70 ∧
    (ready N P j s).registers 78=s.registers 78 := by simp [ready]

theorem ready_memory (N P j : ℕ) (s : MachineState) (a : ℕ)
    (hN : a≠N+j) (hP : a≠P+2*j) (hI : a≠P+2*j+1) :
    (ready N P j s).memory a=s.memory a := by simp [ready,hN,hP,hI]

theorem ready_flag (N P j : ℕ) (s : MachineState) (hN : N+j < P) :
    (ready N P j s).memory (N+j)=s.registers 64 := by
  simp [ready,show N+j≠P+2*j by omega,show N+j≠P+2*j+1 by omega]

theorem ready_other_flag (N P j k : ℕ) (s : MachineState) (hK : N+k < P) (hkj : k≠j) :
    (ready N P j s).memory (N+k)=s.memory (N+k) := by
  exact ready_memory N P j s (N+k) (by omega) (by omega) (by omega)

theorem ready_projection (N P j k : ℕ) (s : MachineState) (hN : N+j < P) :
    readComplex (ready N P j s).memory P k=
      if k=j then ((s.registers 70*s.registers 78:ℝ):ℂ) else readComplex s.memory P k := by
  by_cases hk : k=j
  · subst k
    apply Complex.ext <;> simp [ready,readComplex]
  · have h00 : P+2*k≠P+2*j:=by omega
    have h01 : P+2*k≠P+2*j+1:=by omega
    have h10 : P+2*k+1≠P+2*j:=by omega
    have h11 : P+2*k+1≠P+2*j+1:=by omega
    have hN0 : P+2*k≠N+j:=by omega
    have hN1 : P+2*k+1≠N+j:=by omega
    apply Complex.ext <;> simp [ready,readComplex,hk,h00,h01,h10,h11,hN0,hN1]

end NLALocalIterationLowNumeratorNormalizeStore
end
