module

public import SpectralRegularisation.Implementation.RootQuotientFFTFusedProgramWork

@[expose] public section

/-! Ordinary RAM phase executions. The phase decomposition follows the
previous OrdinaryComplexDotProgramWork execution style (reused with attribution),
with signed rotation and two output streams specific to this implementation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientFFTFusedButterfly
open DeterministicSpectralRegularisation

def initialized (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update s.indices
      62007 1) 62008 2) 62006 0
    registers := Function.update s.registers 9 0}

def selected (s : MachineState) : MachineState :=
  {s with
    pc := 11
    indices := Function.update s.indices 62009
      (if s.indices 62006 < s.indices 62001
        then s.indices 62006+s.indices 62000-s.indices 62001
        else s.indices 62006-s.indices 62001)}

def addressed (s : MachineState) : MachineState :=
  let off := s.indices 62006*s.indices 62008
  {s with
    pc := 17
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 62010 off) 62011 (s.indices 62002+off))
      62013 (s.indices 62004+off)) 62014 (s.indices 62005+off))
      62012 (s.indices 62003+s.indices 62009*s.indices 62008)}

def loaded (s : MachineState) : MachineState :=
  {s with
    pc := 23
    indices := Function.update (Function.update s.indices
      62011 (s.indices 62011+s.indices 62007))
      62012 (s.indices 62012+s.indices 62007)
    registers := Function.update (Function.update (Function.update (Function.update
      s.registers 0 (s.memory (s.indices 62011)))
      1 (s.memory (s.indices 62011+s.indices 62007)))
      2 (s.memory (s.indices 62012)))
      3 (s.memory (s.indices 62012+s.indices 62007))}

def signed (s : MachineState) : MachineState :=
  {s with
    pc := 26
    registers := if s.indices 62006 < s.indices 62001 then
      Function.update (Function.update s.registers 2 (s.registers 9-s.registers 2))
        3 (s.registers 9-s.registers 3)
      else s.registers}

def arithmetic (s : MachineState) : MachineState :=
  {s with
    pc := 30
    registers := Function.update (Function.update (Function.update (Function.update
      s.registers 4 (s.registers 0+s.registers 2))
      5 (s.registers 1+s.registers 3))
      6 (s.registers 0-s.registers 2))
      7 (s.registers 1-s.registers 3)}

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 36
    indices := Function.update (Function.update s.indices
      62013 (s.indices 62013+s.indices 62007))
      62014 (s.indices 62014+s.indices 62007)
    memory := Function.update (Function.update (Function.update (Function.update
      s.memory (s.indices 62013) (s.registers 4))
      (s.indices 62013+s.indices 62007) (s.registers 5))
      (s.indices 62014) (s.registers 6))
      (s.indices 62014+s.indices 62007) (s.registers 7)}

def advanced (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update s.indices 62006 (s.indices 62006+s.indices 62007)}

def bodyResult (s : MachineState) : MachineState :=
  advanced (stored (arithmetic (signed (loaded (addressed (selected s))))))

theorem initialize_execute (s : MachineState) (hp : s.pc=0) :
    execute program 4 s=some (initialized s) := by
  simp [execute,step,program,initialized,hp]

theorem select_execute (s : MachineState) (hp : s.pc=5) :
    execute program (if s.indices 62006 < s.indices 62001 then 4 else 3) s=
      some (selected s) := by
  by_cases h : s.indices 62006 < s.indices 62001 <;>
    simp [execute,step,program,selected,hp,h]

theorem address_execute (s : MachineState) (hp : s.pc=11) :
    execute program 6 s=some (addressed s) := by
  simp [execute,step,program,addressed,hp]

theorem load_execute (s : MachineState) (hp : s.pc=17) :
    execute program 6 s=some (loaded s) := by
  simp [execute,step,program,loaded,hp]

theorem sign_execute (s : MachineState) (hp : s.pc=23) :
    execute program (if s.indices 62006 < s.indices 62001 then 3 else 1) s=
      some (signed s) := by
  by_cases h : s.indices 62006 < s.indices 62001 <;>
    simp [execute,step,program,signed,hp,h]

theorem arithmetic_execute (s : MachineState) (hp : s.pc=26) :
    execute program 4 s=some (arithmetic s) := by
  simp [execute,step,program,arithmetic,hp]

theorem store_execute (s : MachineState) (hp : s.pc=30) :
    execute program 6 s=some (stored s) := by
  simp [execute,step,program,stored,hp]

theorem advance_execute (s : MachineState) (hp : s.pc=36) :
    execute program 2 s=some (advanced s) := by
  simp [execute,step,program,advanced,hp]

end NLARootQuotientFFTFusedButterfly
end
