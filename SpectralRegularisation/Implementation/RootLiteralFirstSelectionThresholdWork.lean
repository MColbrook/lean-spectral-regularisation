module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork

@[expose] public section

/-! Two actual guarded radius divisions and the exact four-way dispatch.
These are the approved raw block claims; the radius/domain will be produced
by the earlier seed/policy/phase/radius stages in the literal endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation

def thresholdFinal (s : MachineState) : MachineState :=
  {s with
    pc:=12
    indices:=Function.update s.indices 114004
      (if s.indices 107800<2 then s.indices 107700 else 0)
    registers:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s.registers
        120000 (s.indices 0:ℝ)) 120001 33554432) 120002 4096)
        120020 ((s.indices 0:ℝ)*33554432/s.registers 106180))
        120021 (4096/s.registers 106180)) 114000 (s.registers 106180))
        114001 (if s.indices 107800<2 then
          (s.indices 0:ℝ)*33554432/s.registers 106180 else 4096/s.registers 106180)}

theorem threshold_correct (initial : MachineState) (hp : initial.pc=0)
    (hr : 0 < initial.registers 106180) (hz : initial.indices 120090=0)
    (htwo : initial.indices 120092=2) :
    ∃ final : MachineState,execute thresholdProgram 10 initial=some final ∧ Halted thresholdProgram final ∧
      final.memory=initial.memory ∧ final.registers 114000=initial.registers 106180 ∧
      final.registers 114001=(if initial.indices 107800<2 then
        (2:ℝ)^25*(initial.indices 0:ℝ)/initial.registers 106180
        else (2:ℝ)^12/initial.registers 106180) ∧
      final.indices 114004=(if initial.indices 107800<2 then initial.indices 107700 else 0) ∧
      (∀ i : ℕ,i≠114004 → final.indices i=initial.indices i) ∧
      (∀ i : ℕ,i≠114000 → i≠114001 → (i<120000 ∨ 120200 ≤ i) →
        final.registers i=initial.registers i) := by
  refine ⟨thresholdFinal initial,?_,rfl,rfl,?_,?_,?_,?_,?_⟩
  · by_cases h : initial.indices 107800<2
    · simp [execute,step,thresholdProgram,hp,hz,htwo,h,thresholdFinal,ne_of_gt hr]
    · simp [execute,step,thresholdProgram,hp,hz,htwo,h,thresholdFinal,ne_of_gt hr]
  · simp [thresholdFinal]
  · by_cases h : initial.indices 107800<2 <;>
      simp [thresholdFinal,h] <;> ring
  · rfl
  · intro i hi
    simp [thresholdFinal,hi]
  · intro i h0 h1 hi
    have ha : i≠120000 := by omega
    have hb : i≠120001 := by omega
    have hc : i≠120002 := by omega
    have hd : i≠120020 := by omega
    have he : i≠120021 := by omega
    simp [thresholdFinal,h0,h1,ha,hb,hc,hd,he]

def decisionFinal (s : MachineState) : MachineState :=
  {s with
    pc:=5
    indices:=Function.update s.indices 120190
      (if s.indices 107800<2 then s.indices 114016 else if s.indices 114013=0 then 0 else 3)}

theorem decision_correct (initial : MachineState) (hp : initial.pc=0)
    (hz : initial.indices 120090=0) (hone : initial.indices 120091=1)
    (htwo : initial.indices 120092=2) :
    ∃ ticks final,execute decisionProgram ticks initial=some final ∧ Halted decisionProgram final ∧
      ticks ≤ 3 ∧ final.memory=initial.memory ∧ final.registers=initial.registers ∧
      final.indices 120190=(if initial.indices 107800<2 then initial.indices 114016
        else if initial.indices 114013=0 then 0 else 3) ∧
      (∀ i : ℕ,i≠120190 → final.indices i=initial.indices i) := by
  have hFrame (i : ℕ) (hi : i≠120190) : (decisionFinal initial).indices i=initial.indices i := by
    simp [decisionFinal,hi]
  by_cases ha : initial.indices 107800<2
  · refine ⟨2,decisionFinal initial,?_,rfl,by decide,rfl,rfl,rfl,hFrame⟩
    simp [execute,step,decisionProgram,hp,hz,hone,htwo,ha,decisionFinal]
  · refine ⟨3,decisionFinal initial,?_,rfl,by decide,rfl,rfl,rfl,hFrame⟩
    by_cases hb : initial.indices 114013=0
    · simp [execute,step,decisionProgram,hp,hz,hone,htwo,ha,hb,decisionFinal]
    · have hc : ¬initial.indices 114013<1 := by omega
      simp [execute,step,decisionProgram,hp,hz,hone,htwo,ha,hb,hc,decisionFinal]

end NLARootLiteralFirstSelection
end
