module

public import SpectralRegularisation.Implementation.ComplexProjectionMachineWork
public import SpectralRegularisation.Implementation.ComplexProjectionMemoryWork

@[expose] public section

/-! Derived loop invariant for the executed coordinate projection. The
memory equation describes precisely the stores already performed. Source
reads follow from that equation and ordinary span separation. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexProjectionData
open DeterministicSpectralRegularisation NLAComplexProjectionMachine NLAComplexProjectionMemory

structure ProjectionData (initial : MachineState) (source realBase imagBase : ℕ)
    (xs : List ℂ) (j : ℕ) (s : MachineState) : Prop where
  sourcePointer : s.indices 2=source+2*j
  realPointer : s.indices 3=realBase+j
  imagPointer : s.indices 4=imagBase+j
  memory_eq : s.memory=projectedMemory initial.memory realBase imagBase xs j
  indicesFrame : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → s.indices i=initial.indices i
  registersFrame : ∀ i, 1  ≤  i → s.registers i=initial.registers i

theorem ready_data (s : MachineState) (source realBase imagBase : ℕ) (xs : List ℂ)
    (hS : s.indices 15=source) (hR : s.indices 16=realBase) (hI : s.indices 17=imagBase) :
    ProjectionData s source realBase imagBase xs 0 (readyState s) := by
  constructor
  · simp [readyState,hS]
  · simp [readyState,hR]
  · simp [readyState,hI]
  · rfl
  · intro i h1 h2 h3 h4 h5
    change Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 1 0) 5 1) 2 (s.indices 15))
      3 (s.indices 16)) 4 (s.indices 17) i=_
    rw [Function.update_of_ne h4,Function.update_of_ne h3,Function.update_of_ne h2,
      Function.update_of_ne h5,Function.update_of_ne h1]
  · intro i hi;rfl

theorem row_next (initial s : MachineState) (source realBase imagBase : ℕ) (xs : List ℂ) (j : ℕ)
    (h : ProjectionData initial source realBase imagBase xs j s) :
    ProjectionData initial source realBase imagBase xs (j+1)
      (countedLoopBump (rowState s (xs.getD j 0)) 1 5 5) := by
  constructor
  · change Function.update (rowState s (xs.getD j 0)).indices 1
      ((rowState s (xs.getD j 0)).indices 1+(rowState s (xs.getD j 0)).indices 5) 2=_
    rw [Function.update_of_ne (by decide : 2 ≠ 1)]
    change Function.update (Function.update (Function.update s.indices 2 (s.indices 2+2))
      3 (s.indices 3+1)) 4 (s.indices 4+1) 2=_
    rw [Function.update_of_ne (by decide : 2 ≠ 4),Function.update_of_ne (by decide : 2 ≠ 3),Function.update_self,h.sourcePointer]
    omega
  · change Function.update (rowState s (xs.getD j 0)).indices 1
      ((rowState s (xs.getD j 0)).indices 1+(rowState s (xs.getD j 0)).indices 5) 3=_
    rw [Function.update_of_ne (by decide : 3 ≠ 1)]
    change Function.update (Function.update (Function.update s.indices 2 (s.indices 2+2))
      3 (s.indices 3+1)) 4 (s.indices 4+1) 3=_
    rw [Function.update_of_ne (by decide : 3 ≠ 4),Function.update_self,h.realPointer]
    omega
  · change Function.update (rowState s (xs.getD j 0)).indices 1
      ((rowState s (xs.getD j 0)).indices 1+(rowState s (xs.getD j 0)).indices 5) 4=_
    rw [Function.update_of_ne (by decide : 4 ≠ 1)]
    change Function.update (Function.update (Function.update s.indices 2 (s.indices 2+2))
      3 (s.indices 3+1)) 4 (s.indices 4+1) 4=_
    rw [Function.update_self,h.imagPointer]
    omega
  · change storePair s.memory (s.indices 3) (s.indices 4) (xs.getD j 0)=
      storePair (projectedMemory initial.memory realBase imagBase xs j)
        (realBase+j) (imagBase+j) (xs.getD j 0)
    rw [h.memory_eq,h.realPointer,h.imagPointer]
  · intro i h1 h2 h3 h4 h5
    change Function.update (rowState s (xs.getD j 0)).indices 1
      ((rowState s (xs.getD j 0)).indices 1+(rowState s (xs.getD j 0)).indices 5) i=_
    rw [Function.update_of_ne h1]
    change Function.update (Function.update (Function.update s.indices 2 (s.indices 2+2))
      3 (s.indices 3+1)) 4 (s.indices 4+1) i=_
    rw [Function.update_of_ne h4,Function.update_of_ne h3,Function.update_of_ne h2]
    exact h.indicesFrame i h1 h2 h3 h4 h5
  · intro i hi
    change Function.update s.registers 0 (xs.getD j 0).im i=_
    rw [Function.update_of_ne (by omega : i ≠ 0)]
    exact h.registersFrame i hi

theorem current_reads (initial s : MachineState) (source realBase imagBase : ℕ)
    (xs : List ℂ) (j : ℕ) (h : ProjectionData initial source realBase imagBase xs j s)
    (hj : j ≤ xs.length) (hRead : ReadsComplex initial.memory source xs)
    (hR : realBase+xs.length ≤ source ∨ source+2*xs.length ≤ realBase)
    (hI : imagBase+xs.length ≤ source ∨ source+2*xs.length ≤ imagBase) :
    ReadsComplex s.memory source xs := by
  rw [h.memory_eq]
  exact projected_preserves_source initial.memory source realBase imagBase xs j hj hR hI hRead

theorem row_safe_input (initial s : MachineState) (source realBase imagBase : ℕ)
    (xs : List ℂ) (j : ℕ) (h : ProjectionData initial source realBase imagBase xs j s)
    (hj : j < xs.length) (hRead : ReadsComplex initial.memory source xs)
    (hR : realBase+xs.length ≤ source ∨ source+2*xs.length ≤ realBase)
    (hI : imagBase+xs.length ≤ source ∨ source+2*xs.length ≤ imagBase) :
    s.memory (s.indices 2)=(xs.getD j 0).re ∧
      s.memory (s.indices 2+1)=(xs.getD j 0).im ∧ s.indices 2+1 ≠ s.indices 3 := by
  have hr:=current_reads initial s source realBase imagBase xs j h hj.le hRead hR hI
  rw [h.sourcePointer,h.realPointer]
  refine ⟨(hr j hj).1,(hr j hj).2,?_⟩
  rcases hR with hR|hR  <;> omega

end NLAComplexProjectionData
end
