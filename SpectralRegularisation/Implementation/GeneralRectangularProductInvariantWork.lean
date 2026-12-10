module

public import SpectralRegularisation.Implementation.GeneralRectangularProductControlWork
public import SpectralRegularisation.Implementation.GeneralRectangularProductWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAGeneralRectangularProductInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAGeneralRectangularProductProgram NLAGeneralRectangularProductCalls
open NLAGeneralRectangularProductMetadata NLAGeneralRectangularProductWords

structure Accumulated (initial : MachineState) (m n k K L B filled : ℕ)
    (s : MachineState) : Prop where
  entries : ∀r, r < m → ∀c, c < n → r*n+c < filled →
    readComplex s.memory B (r*n+c)=entryValue initial.memory n k K L r c
  memory_frame : ∀x, x < B ∨ B+2*filled≤x → s.memory x=initial.memory x
  indices_high : ∀r,47200≤r → s.indices r=initial.indices r
  registers_high : ∀r,8≤r → s.registers r=initial.registers r

theorem accumulated_transfer (initial : MachineState) (m n k K L B filled : ℕ)
    (s t : MachineState) (h : Accumulated initial m n k K L B filled s)
    (hm : t.memory=s.memory)
    (hi : ∀r,47200≤r → t.indices r=s.indices r)
    (hr : ∀r,8≤r → t.registers r=s.registers r) :
    Accumulated initial m n k K L B filled t := by
  constructor
  · simpa [hm] using h.entries
  · simpa [hm] using h.memory_frame
  · intro r hri;exact (hi r hri).trans (h.indices_high r hri)
  · intro r hri;exact (hr r hri).trans (h.registers_high r hri)

theorem accumulated_prepared (initial : MachineState) (m n k K L B filled b next : ℕ)
    (s : MachineState) (h : Accumulated initial m n k K L B filled s)
    (xs : List Assignment)
    (hx : xs=headerAssignments ∨ xs=rowAssignments ∨ xs=dotAssignments ∨
      xs=columnAssignments ∨ xs=nextRowAssignments ∨ xs=returnAssignments) :
    Accumulated initial m n k K L B filled (prepared b next xs s) := by
  exact accumulated_transfer initial m n k K L B filled s _ h
    (prepared_memory b next xs s) (setting_high b next xs s hx)
    (fun _ _=>congrFun (prepared_reals b next xs s) _)

theorem accumulated_initial (m n k K L B : ℕ) (s : MachineState) :
    Accumulated s m n k K L B 0 s := by
  constructor
  · intro r hr c hc hf;omega
  · intro x hx;rfl
  · intro r hr;rfl
  · intro r hr;rfl

theorem accumulated_store (initial : MachineState) (m n k K L B row col : ℕ)
    (s t : MachineState) (h : Accumulated initial m n k K L B (row*n+col) s)
    (hr : row < m) (hc : col < n)
    (hw : readComplex t.memory (B+2*(row*n+col)) 0=
      entryValue initial.memory n k K L row col)
    (hm : ∀x, x < B+2*(row*n+col) ∨ B+2*(row*n+col)+2≤x →
      t.memory x=s.memory x)
    (hi : ∀r,47200≤r → t.indices r=s.indices r)
    (hre : ∀r,8≤r → t.registers r=s.registers r) :
    Accumulated initial m n k K L B (row*n+col+1) t := by
  constructor
  · intro r hkr c hcn hf
    by_cases hold : r*n+c < row*n+col
    · have hp : readComplex t.memory B (r*n+c)=readComplex s.memory B (r*n+c) :=
        read_before_store _ _ B _ _ hm (by omega)
      exact hp.trans (h.entries r hkr c hcn hold)
    · have he : r*n+c=row*n+col := by omega
      obtain ⟨rfl,rfl⟩:=flatten_injective n row col r c hcn hc he
      simpa [read_shift] using hw
  · intro x hx
    have hd : x < B+2*(row*n+col) ∨ B+2*(row*n+col)+2≤x := by omega
    rw [hm x hd]
    exact h.memory_frame x (by omega)
  · intro r hri;exact (hi r hri).trans (h.indices_high r hri)
  · intro r hri;exact (hre r hri).trans (h.registers_high r hri)

end NLAGeneralRectangularProductInvariant
