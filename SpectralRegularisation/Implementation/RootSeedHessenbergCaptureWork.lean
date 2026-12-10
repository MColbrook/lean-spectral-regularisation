module

public import SpectralRegularisation.Implementation.RootSeedHessenbergCaptureFieldWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootComplexPairMix

def capturedState (s : MachineState) : MachineState :=
  capture5 (capture4 (capture3 (capture2 (capture1 (capture0 s)))))

structure Cache (initial current : MachineState) : Prop where
  count : current.indices 48000=initial.indices 0
  hbase : current.indices 48001=initial.indices 15
  ubase : current.indices 48002=initial.indices 16
  vbase : current.indices 48003=initial.indices 17
  bits : current.indices 48004=initial.indices 18
  column : current.indices 48005=initial.indices 19
  first : current.indices 48006=initial.indices 20
  second : current.indices 48007=initial.indices 21
  zero : current.indices 48008=0
  two : current.indices 48009=2
  one : current.indices 48014=1

theorem captureProgram_execute (s : MachineState) (hpc : s.pc=0) :
    execute captureProgram 26 s=some (capturedState s) ∧ Halted captureProgram (capturedState s) := by
  have h0:=capture0_execute s hpc
  have h1:=capture1_execute (capture0 s) rfl
  have h2:=capture2_execute (capture1 (capture0 s)) rfl
  have h3:=capture3_execute (capture2 (capture1 (capture0 s))) rfl
  have h4:=capture4_execute (capture3 (capture2 (capture1 (capture0 s)))) rfl
  have h5:=capture5_execute (capture4 (capture3 (capture2 (capture1 (capture0 s))))) rfl
  exact ⟨execute_join h0 (execute_join h1 (execute_join h2 (execute_join h3 (execute_join h4 h5)))),
    by simp [Halted,capturedState,capture5,captureProgram]⟩

theorem capture_cache (s : MachineState) : Cache s (capturedState s) := by
  constructor <;> simp [capturedState,capture5,capture4,capture3,capture2,capture1,capture0]

theorem capture_values (s : MachineState) :
    (capturedState s).indices 0=s.indices 18 ∧
    (⟨(capturedState s).registers 0,(capturedState s).registers 1⟩ : ℂ)=
      cell s.memory (s.indices 15) 2 (s.indices 0*s.indices 20+s.indices 19) ∧
    (⟨(capturedState s).registers 2,(capturedState s).registers 3⟩ : ℂ)=
      cell s.memory (s.indices 15) 2 (s.indices 0*s.indices 21+s.indices 19) := by
  constructor
  · simp [capturedState,capture5,capture4,capture3,capture2,capture1,capture0]
  constructor <;> apply Complex.ext <;>
    simp [capturedState,capture5,capture4,capture3,capture2,capture1,capture0,cell]

theorem capture_frame (s : MachineState) :
    (capturedState s).memory=s.memory ∧
    (∀r, 4 ≤ r → (capturedState s).registers r=s.registers r) ∧
    (∀i, i ≠ 0 → (i < 48000 ∨ 48015 ≤ i) → (capturedState s).indices i=s.indices i) := by
  refine ⟨rfl,?_,?_⟩
  · intro r hr
    simp [capturedState,capture5,capture4,capture3,capture2,capture1,capture0,
      show r ≠ 0 by omega,show r ≠ 1 by omega,show r ≠ 2 by omega,show r ≠ 3 by omega]
  · intro i hi hr
    simp [capturedState,capture5,capture4,capture3,capture2,capture1,capture0,
      hi,show i ≠ 48000 by omega,show i ≠ 48001 by omega,show i ≠ 48002 by omega,
      show i ≠ 48003 by omega,show i ≠ 48004 by omega,show i ≠ 48005 by omega,
      show i ≠ 48006 by omega,show i ≠ 48007 by omega,show i ≠ 48008 by omega,
      show i ≠ 48009 by omega,show i ≠ 48010 by omega,show i ≠ 48014 by omega]

end NLARootSeedHessenbergPair
end
