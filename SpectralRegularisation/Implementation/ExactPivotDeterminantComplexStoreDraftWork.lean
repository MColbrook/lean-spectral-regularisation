module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantRowMemoryDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantSwapBodyDraftWork

@[expose] public section

/-! Proof-only interpretation of two actual real stores. putComplex is a memory function
used in the proof, not a new RAM instruction. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open NLAPolynomialDegree

def putComplex (memory : ℕ→ℝ) (address : ℕ) (value : ℂ) : ℕ→ℝ :=
  Function.update (Function.update memory address value.re) (address+1) value.im

theorem putComplex_same (memory : ℕ→ℝ) (address : ℕ) (value : ℂ) :
    readComplex (putComplex memory address value) address 0=value := by
  apply Complex.ext <;> simp [readComplex,putComplex]

theorem putComplex_matrix (k arena : ℕ) (i c : Fin k) (memory : ℕ→ℝ) (value : ℂ) :
    sourceMatrix k arena (putComplex memory (arena+2*(i.val*k+c.val)) value)=
      entryChanged (sourceMatrix k arena memory) i c value := by
  ext row col
  by_cases hCell : row=i ∧ col=c
  · rcases hCell with ⟨hRow,hCol⟩
    subst row
    subst col
    have he:=(readComplex_shift (putComplex memory (arena+2*(i.val*k+c.val)) value)
      arena (i.val*k+c.val)).symm.trans (putComplex_same memory _ value)
    simpa [entryChanged,sourceMatrix] using he
  · have hNe : row.val*k+col.val ≠ i.val*k+c.val := by
      intro heq;exact hCell (rowIndex_injective row col i c heq)
    have hm : readComplex (putComplex memory (arena+2*(i.val*k+c.val)) value) arena (row.val*k+col.val)=
        readComplex memory arena (row.val*k+col.val) := by
      apply Complex.ext
      · change Function.update (Function.update memory (arena+2*(i.val*k+c.val)) value.re)
          (arena+2*(i.val*k+c.val)+1) value.im (arena+2*(row.val*k+col.val))=memory _
        rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      · change Function.update (Function.update memory (arena+2*(i.val*k+c.val)) value.re)
          (arena+2*(i.val*k+c.val)+1) value.im (arena+2*(row.val*k+col.val)+1)=memory _
        rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    simpa only [sourceMatrix,entryChanged,if_neg hCell] using hm

theorem putComplex_outside (k arena : ℕ) (i c : Fin k) (memory : ℕ→ℝ) (value : ℂ)
    (address : ℕ) (hOutside : address < arena ∨ arena+2*k*k ≤ address) :
    putComplex memory (arena+2*(i.val*k+c.val)) value address=memory address := by
  have hIndex : i.val*k+c.val < k*k := by
    calc
      _ < i.val*k+k := Nat.add_lt_add_left c.isLt _
      _ = (i.val+1)*k := by ring
      _ ≤ k*k := Nat.mul_le_mul_right k i.isLt
  have hr : address ≠ arena+2*(i.val*k+c.val) := by
    rcases hOutside with hOutside|hOutside <;> nlinarith
  have hi : address ≠ arena+2*(i.val*k+c.val)+1 := by
    rcases hOutside with hOutside|hOutside <;> nlinarith
  simp [putComplex,hr,hi]

theorem swapBody_memory (k arena : ℕ) (j p c : Fin k) (s : DeterministicSpectralRegularisation.MachineState)
    (hK : s.indices 42603=k) (hJ : s.indices 42620=j.val) (hP : s.indices 42621=p.val)
    (hC : s.indices 42624=c.val) (hA : s.indices 42605=arena)
    (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2) :
    (swapBumped s).memory=
      putComplex (putComplex s.memory (arena+2*(j.val*k+c.val)) (sourceMatrix k arena s.memory p c))
        (arena+2*(p.val*k+c.val)) (sourceMatrix k arena s.memory j c) := by
  have ha : swapFirstAddress s=arena+2*(j.val*k+c.val) := by
    simp only [swapFirstAddress,hJ,hK,hC,hTwo,hA];ring
  have hb : swapSecondAddress s=arena+2*(p.val*k+c.val) := by
    simp only [swapSecondAddress,hP,hK,hC,hTwo,hA];ring
  simp only [swapBumped,swapStored,putComplex,sourceMatrix,readComplex,ha,hb,hOne]

theorem swapBody_matrix (k arena : ℕ) (j p c : Fin k) (s : DeterministicSpectralRegularisation.MachineState)
    (hK : s.indices 42603=k) (hJ : s.indices 42620=j.val) (hP : s.indices 42621=p.val)
    (hC : s.indices 42624=c.val) (hA : s.indices 42605=arena)
    (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2) :
    sourceMatrix k arena (swapBumped s).memory=
      entryChanged (entryChanged (sourceMatrix k arena s.memory) j c (sourceMatrix k arena s.memory p c))
        p c (sourceMatrix k arena s.memory j c) := by
  rw [swapBody_memory k arena j p c s hK hJ hP hC hA hOne hTwo]
  have hSecond:=putComplex_matrix k arena p c
    (putComplex s.memory (arena+2*(j.val*k+c.val)) (sourceMatrix k arena s.memory p c))
    (sourceMatrix k arena s.memory j c)
  exact hSecond.trans (congrArg (fun A=>entryChanged A p c (sourceMatrix k arena s.memory j c))
    (putComplex_matrix k arena j c s.memory (sourceMatrix k arena s.memory p c)))

theorem swapBody_outside (k arena : ℕ) (j p c : Fin k) (s : DeterministicSpectralRegularisation.MachineState)
    (hK : s.indices 42603=k) (hJ : s.indices 42620=j.val) (hP : s.indices 42621=p.val)
    (hC : s.indices 42624=c.val) (hA : s.indices 42605=arena)
    (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2)
    (address : ℕ) (hOutside : address < arena ∨ arena+2*k*k ≤ address) :
    (swapBumped s).memory address=s.memory address := by
  rw [swapBody_memory k arena j p c s hK hJ hP hC hA hOne hTwo]
  rw [putComplex_outside k arena p c _ _ address hOutside,
    putComplex_outside k arena j c _ _ address hOutside]

end NLAExactPivotDeterminantDraft
