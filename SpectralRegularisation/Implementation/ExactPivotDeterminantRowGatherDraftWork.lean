module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantRowArithmeticDraftWork

@[expose] public section

/-! Complete 26-instruction trailing-entry body, with actual row/pivot loads before the
complex arithmetic and the two stores. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

def rowAddress (s : MachineState) : ℕ :=
  (s.indices 42622*s.indices 42603+s.indices 42623)*s.indices 42602+s.indices 42605

def pivotAddress (s : MachineState) : ℕ :=
  (s.indices 42620*s.indices 42603+s.indices 42623)*s.indices 42602+s.indices 42605

def rowAddressReady (s : MachineState) : MachineState :=
  { s with
    pc := 104
    indices := Function.update (Function.update s.indices 42630 (rowAddress s))
      42631 (rowAddress s+s.indices 42601) }

def rowAddresses (s : MachineState) : MachineState :=
  { rowAddressReady s with
    pc := 109
    indices := Function.update (Function.update (rowAddressReady s).indices 42632 (pivotAddress s))
      42633 (pivotAddress s+s.indices 42601) }

def loadedEntry (s : MachineState) : MachineState :=
  { rowAddresses s with
    pc := 113
    registers := Function.update (Function.update (Function.update (Function.update s.registers
      14 (s.memory (rowAddress s))) 15 (s.memory (rowAddress s+s.indices 42601)))
      16 (s.memory (pivotAddress s))) 17 (s.memory (pivotAddress s+s.indices 42601)) }

theorem rowAddressReady_execute (s : MachineState) (hp : s.pc=99) :
    execute determinantProgram 5 s=some (rowAddressReady s) := by
  simp [execute,step,determinantProgram,hp,rowAddressReady,rowAddress]

theorem rowAddresses_execute (s : MachineState) :
    execute determinantProgram 5 (rowAddressReady s)=some (rowAddresses s) := by
  simp [execute,step,determinantProgram,rowAddressReady,rowAddresses,rowAddress,pivotAddress]

theorem loadedEntry_execute (s : MachineState) (hp : s.pc=99) :
    execute determinantProgram 14 s=some (loadedEntry s) := by
  have he : execute determinantProgram 4 (rowAddresses s)=some (loadedEntry s) := by
    simp [execute,step,determinantProgram,loadedEntry,rowAddresses,rowAddressReady]
  rw [show 14=5+(5+4) from rfl,execute_add,rowAddressReady_execute s hp,Option.bind_some,
    execute_add,rowAddresses_execute s,Option.bind_some]
  exact he

theorem loadedEntry_row (s : MachineState) (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2) :
    (⟨(loadedEntry s).registers 14,(loadedEntry s).registers 15⟩:ℂ)=
      readComplex s.memory (s.indices 42605) (s.indices 42622*s.indices 42603+s.indices 42623) := by
  have ha : rowAddress s=s.indices 42605+2*(s.indices 42622*s.indices 42603+s.indices 42623) := by
    simp only [rowAddress,hTwo];ring
  apply Complex.ext <;> simp [loadedEntry,readComplex,ha,hOne]

theorem loadedEntry_pivot (s : MachineState) (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2) :
    (⟨(loadedEntry s).registers 16,(loadedEntry s).registers 17⟩:ℂ)=
      readComplex s.memory (s.indices 42605) (s.indices 42620*s.indices 42603+s.indices 42623) := by
  have ha : pivotAddress s=s.indices 42605+2*(s.indices 42620*s.indices 42603+s.indices 42623) := by
    simp only [pivotAddress,hTwo];ring
  apply Complex.ext <;> simp [loadedEntry,readComplex,ha,hOne]

def columnAdvanced (s : MachineState) : MachineState :=
  { s with
    pc := 98
    indices := Function.update s.indices 42623 (s.indices 42623+s.indices 42601) }

theorem columnAdvanced_execute (s : MachineState) (hp : s.pc=123) :
    execute determinantProgram 2 s=some (columnAdvanced s) := by
  simp [execute,step,determinantProgram,hp,columnAdvanced]

def updatedColumn (s : MachineState) : MachineState := columnAdvanced (storedEntry (loadedEntry s))

theorem updatedColumn_execute (s : MachineState) (hp : s.pc=99) :
    execute determinantProgram 26 s=some (updatedColumn s) := by
  rw [show 26=14+(10+2) from rfl,execute_add,loadedEntry_execute s hp,Option.bind_some,
    execute_add,storedEntry_execute (loadedEntry s) rfl,Option.bind_some]
  exact columnAdvanced_execute _ rfl

theorem updatedColumn_value (s : MachineState) (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2) :
    readComplex (updatedColumn s).memory (rowAddress s) 0=
      readComplex s.memory (s.indices 42605) (s.indices 42622*s.indices 42603+s.indices 42623)-
        (⟨s.registers 12,s.registers 13⟩:ℂ)*
          readComplex s.memory (s.indices 42605) (s.indices 42620*s.indices 42603+s.indices 42623) := by
  have hAdjacent : (loadedEntry s).indices 42631=(loadedEntry s).indices 42630+1 := by
    simp [loadedEntry,rowAddresses,rowAddressReady,hOne]
  have he:=storedEntry_value (loadedEntry s) hAdjacent
  have ha : (loadedEntry s).indices 42630=rowAddress s := by
    simp [loadedEntry,rowAddresses,rowAddressReady]
  rw [ha,loadedEntry_row s hOne hTwo,loadedEntry_pivot s hOne hTwo] at he
  simpa [updatedColumn,columnAdvanced,loadedEntry] using he

theorem updatedColumn_memory_frame (s : MachineState) (hOne : s.indices 42601=1) (address : ℕ)
    (hR : address ≠ rowAddress s) (hI : address ≠ rowAddress s+1) :
    (updatedColumn s).memory address=s.memory address := by
  have hr : address ≠ (loadedEntry s).indices 42630 := by
    simpa [loadedEntry,rowAddresses,rowAddressReady] using hR
  have hi : address ≠ (loadedEntry s).indices 42631 := by
    simpa [loadedEntry,rowAddresses,rowAddressReady,hOne] using hI
  simpa [updatedColumn,columnAdvanced,loadedEntry,rowAddresses,rowAddressReady] using
    storedEntry_memory_frame (loadedEntry s) address hr hi

end NLAExactPivotDeterminantDraft
