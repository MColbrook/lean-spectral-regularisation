module

public import SpectralRegularisation.Implementation.OffsetPhaseRowsWork
public import SpectralRegularisation.Implementation.PhaseTrialAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseOffsetTrialProgram
open DeterministicSpectralRegularisation NLAOffsetPhaseRows NLAPhaseFlagTrial

def rowReturn : Instruction := .copy 0 0 35
def rowPrefix : Program := rowsProgram.map (relocateInstruction 0 rowReturn)
def flagSetup : Program := [
  .indexLiteral 37020 0 36,.indexAdd 37023 39000 37020 37,
  .indexAdd 37000 39001 37020 38,.indexAdd 37021 39004 37020 39,
  .indexAdd 37020 39005 37020 40]

def beforeSelect : Program := rowPrefix++flagSetup
def evaluatedProgram : Program := embedProgram beforeSelect selectProgram [] .halt
def evaluatedClock (M count : ℕ) : ℕ := 24*count+17+selectClock M count

def flagReady (s : MachineState) : MachineState :=
  let ix:=Function.update s.indices 37020 0
  let ix:=Function.update ix 37023 (s.indices 39000)
  let ix:=Function.update ix 37000 (s.indices 39001)
  {s with pc:=40,indices:=Function.update (Function.update ix 37021 (s.indices 39004)) 37020 (s.indices 39005)}

theorem rowPrefix_length : rowPrefix.length=35 := by simp [rowPrefix,rowsProgram_length]
theorem flagSetup_length : flagSetup.length=5 := by decide
theorem beforeSelect_length : beforeSelect.length=40 := by
  simp [beforeSelect,rowPrefix_length,flagSetup_length]
theorem evaluatedProgram_length : evaluatedProgram.length=170 := by
  simp [evaluatedProgram,embedProgram,beforeSelect_length,selectProgram_length]

theorem as_rows_embed : evaluatedProgram=embedProgram [] rowsProgram
    (flagSetup++selectProgram.map (relocateInstruction 40 .halt)) rowReturn := by
  simp [evaluatedProgram,embedProgram,beforeSelect,rowPrefix,rowsProgram_length,flagSetup_length,List.append_assoc]

theorem flagSetup_execute (s : MachineState) (hp : s.pc=35) :
    execute evaluatedProgram 5 s=some (flagReady s) := by
  have hsplit : evaluatedProgram=rowPrefix++flagSetup++selectProgram.map (relocateInstruction 40 .halt) := by
    simp [evaluatedProgram,embedProgram,beforeSelect,rowPrefix_length,flagSetup_length,List.append_assoc]
  have hf (i : ℕ) (hi : i<5) : evaluatedProgram[35+i]?=flagSetup[i]? := by
    rw [hsplit,List.append_assoc,List.getElem?_append_right (by rw [rowPrefix_length];omega)]
    simp only [rowPrefix_length,Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simpa only [flagSetup_length] using hi)
  have h0:=hf 0 (by decide);have h1:=hf 1 (by decide)
  have h2:=hf 2 (by decide);have h3:=hf 3 (by decide);have h4:=hf 4 (by decide)
  norm_num [flagSetup] at h0 h1 h2 h3 h4
  simp [execute,step,hp,h0,h1,h2,h3,h4,flagReady]

end NLAPhaseOffsetTrialProgram
