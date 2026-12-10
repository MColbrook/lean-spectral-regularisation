module

public import SpectralRegularisation.Implementation.RootSeedHessenbergSetupFieldWork
public import SpectralRegularisation.Implementation.RootSeedHessenbergCaptureWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

def cacheIndex (i : ℕ) : Prop := (48000 ≤ i ∧ i ≤ 48009) ∨ i=48014

theorem Cache.preserved {s u f : MachineState} (h : Cache s u)
    (hi : ∀i, cacheIndex i → f.indices i=u.indices i) : Cache s f := by
  constructor
  · exact (hi 48000 (by left;omega)).trans h.count
  · exact (hi 48001 (by left;omega)).trans h.hbase
  · exact (hi 48002 (by left;omega)).trans h.ubase
  · exact (hi 48003 (by left;omega)).trans h.vbase
  · exact (hi 48004 (by left;omega)).trans h.bits
  · exact (hi 48005 (by left;omega)).trans h.column
  · exact (hi 48006 (by left;omega)).trans h.first
  · exact (hi 48007 (by left;omega)).trans h.second
  · exact (hi 48008 (by left;omega)).trans h.zero
  · exact (hi 48009 (by left;omega)).trans h.two
  · exact (hi 48014 (by right;rfl)).trans h.one

theorem row_setup_values (baseRegister : ℕ) (s : MachineState)
    (hbase : 48000 ≤ baseRegister ∧ baseRegister ≤ 48009)
    (hz : s.indices 48008=0) (htwo : s.indices 48009=2) :
    (rowSetupState baseRegister s).indices 0=s.indices 48000 ∧
    (rowSetupState baseRegister s).indices 15=s.indices baseRegister+2*(s.indices 48000*s.indices 48006) ∧
    (rowSetupState baseRegister s).indices 16=s.indices baseRegister+2*(s.indices 48000*s.indices 48007) ∧
    (rowSetupState baseRegister s).indices 17=2 := by
  simp [rowSetupState,hz,htwo,Function.update_apply,
    show baseRegister ≠ 48010 by omega,show baseRegister ≠ 15 by omega,
    show baseRegister ≠ 16 by omega,show baseRegister ≠ 0 by omega,show baseRegister ≠ 17 by omega]

theorem column_setup_values (baseRegister : ℕ) (s : MachineState)
    (hbase : 48000 ≤ baseRegister ∧ baseRegister ≤ 48009)
    (hz : s.indices 48008=0) (htwo : s.indices 48009=2) :
    (columnSetupState baseRegister s).indices 0=s.indices 48000 ∧
    (columnSetupState baseRegister s).indices 15=s.indices baseRegister+2*s.indices 48006 ∧
    (columnSetupState baseRegister s).indices 16=s.indices baseRegister+2*s.indices 48007 ∧
    (columnSetupState baseRegister s).indices 17=2*s.indices 48000 := by
  simp [columnSetupState,hz,htwo,Function.update_apply,
    show baseRegister ≠ 48010 by omega,show baseRegister ≠ 15 by omega,
    show baseRegister ≠ 16 by omega,show baseRegister ≠ 0 by omega,show baseRegister ≠ 17 by omega]

theorem row_setup_frame (baseRegister : ℕ) (s : MachineState) :
    (rowSetupState baseRegister s).memory=s.memory ∧
    (rowSetupState baseRegister s).registers=s.registers ∧
    (∀i, i ≠ 0 → i ≠ 15 → i ≠ 16 → i ≠ 17 → i ≠ 48010 →
      (rowSetupState baseRegister s).indices i=s.indices i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i h0 h15 h16 h17 htemp
  simp [rowSetupState,Function.update_apply,h0,h15,h16,h17,htemp]

theorem column_setup_frame (baseRegister : ℕ) (s : MachineState) :
    (columnSetupState baseRegister s).memory=s.memory ∧
    (columnSetupState baseRegister s).registers=s.registers ∧
    (∀i, i ≠ 0 → i ≠ 15 → i ≠ 16 → i ≠ 17 → i ≠ 48010 →
      (columnSetupState baseRegister s).indices i=s.indices i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i h0 h15 h16 h17 htemp
  simp [columnSetupState,Function.update_apply,h0,h15,h16,h17,htemp]

theorem save_left_data (s : MachineState) :
    (saveLeftState s).memory=s.memory ∧ (saveLeftState s).indices=s.indices ∧
    NLARootSeedPairCoefficients.coefficients (saveLeftState s).registers 80=
      NLARootSeedPairCoefficients.coefficients s.registers 60 ∧
    (∀r, (r < 80 ∨ 88 ≤ r) → (saveLeftState s).registers r=s.registers r) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [NLARootSeedPairCoefficients.coefficients,saveLeftState]
  · intro r hr
    simp [saveLeftState,Function.update_apply,show r ≠ 80 by omega,show r ≠ 81 by omega,
      show r ≠ 82 by omega,show r ≠ 83 by omega,show r ≠ 84 by omega,show r ≠ 85 by omega,
      show r ≠ 86 by omega,show r ≠ 87 by omega]

theorem transpose_right_data (s : MachineState) :
    (transposeRightState s).memory=s.memory ∧ (transposeRightState s).indices=s.indices ∧
    NLARootSeedPairCoefficients.coefficients (transposeRightState s).registers 60=
      (NLARootSeedPairCoefficients.coefficients s.registers 68).transpose ∧
    (∀r, (r < 60 ∨ 68 ≤ r) → (transposeRightState s).registers r=s.registers r) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [NLARootSeedPairCoefficients.coefficients,transposeRightState,Matrix.transpose_apply]
  · intro r hr
    simp [transposeRightState,Function.update_apply,show r ≠ 60 by omega,show r ≠ 61 by omega,
      show r ≠ 62 by omega,show r ≠ 63 by omega,show r ≠ 64 by omega,show r ≠ 65 by omega,
      show r ≠ 66 by omega,show r ≠ 67 by omega]

theorem restore_values (s : MachineState) (hz : s.indices 48008=0) :
    (restoreState s).indices 0=s.indices 48000 ∧
    (restoreState s).indices 15=s.indices 48001 ∧
    (restoreState s).indices 16=s.indices 48002 ∧
    (restoreState s).indices 17=s.indices 48003 ∧
    (restoreState s).indices 18=s.indices 48004 ∧
    (restoreState s).indices 19=s.indices 48005 ∧
    (restoreState s).indices 20=s.indices 48006 ∧
    (restoreState s).indices 21=s.indices 48007 := by
  simp [restoreState,hz]

theorem restore_frame (s : MachineState) :
    (restoreState s).memory=s.memory ∧ (restoreState s).registers=s.registers ∧
    (∀i, 22 ≤ i → (restoreState s).indices i=s.indices i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  simp [restoreState,Function.update_apply,show i ≠ 0 by omega,show i ≠ 15 by omega,
    show i ≠ 16 by omega,show i ≠ 17 by omega,show i ≠ 18 by omega,show i ≠ 19 by omega,
    show i ≠ 20 by omega,show i ≠ 21 by omega]

end NLARootSeedHessenbergPair
end
