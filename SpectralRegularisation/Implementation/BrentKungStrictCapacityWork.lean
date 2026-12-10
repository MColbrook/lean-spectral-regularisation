module

public import SpectralRegularisation.Implementation.BrentKungCapacityWork

@[expose] public section

/-! The source trace family includes powers1,...,e.  Incrementing the ordinary
input before the checked square-capacity loop ensures k^2>e, including exact
square inputs.  The predecessor-power argument retains k^2<=4max(1,e). -/

noncomputable section
namespace NLABrentKungStrictCapacity
open DeterministicSpectralRegularisation NLABrentKungCapacity

def successorCode : Program := [.indexLiteral 104 1 1,.indexAdd 105 105 104 2]

def strictCapacityProgram : Program := embedProgram successorCode capacityProgram [] .halt

def ready (e : ℕ) (s : MachineState) : MachineState :=
  {s with pc := 2, indices := Function.update (Function.update s.indices 104 1) 105 (e+1)}

theorem strictCapacityProgram_length : strictCapacityProgram.length=9 := by decide

theorem setup_execute (e : ℕ) (s : MachineState) (hpc : s.pc=0) (hE : s.indices 105=e) :
    execute strictCapacityProgram 2 s=some (ready e s) := by
  simp [execute,step,strictCapacityProgram,successorCode,embedProgram,capacityProgram,hpc,hE,ready]

theorem strictCapacityProgram_correct (e : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (hE : initial.indices 105=e) :
    ∃ final, execute strictCapacityProgram (4*Nat.clog 4 (e+1)+6) initial=some final ∧
      Halted strictCapacityProgram final ∧ final.pc=8 ∧
      final.indices 100=2^(Nat.clog 4 (e+1)) ∧
      final.indices 102=final.indices 100*final.indices 100 ∧
      e < final.indices 102 ∧ 0 < final.indices 100 ∧ final.indices 102 ≤ 4*max 1 e ∧
      final.indices 105=e+1 ∧ final.memory=initial.memory ∧ final.registers=initial.registers ∧
      (∀ i, i≠100 → i≠101 → i≠102 → i≠104 → i≠105 → final.indices i=initial.indices i) := by
  let t := ready e initial
  obtain ⟨result,hRun,hHalt,hPc,hSide,hSquare,hCover,hPositive,hUpper,hMemory,hRegisters,hIndices⟩ :=
    capacityProgram_correct (e+1) {t with pc := 0} rfl (by simp [t,ready])
  have hStart : relocateState successorCode.length {t with pc := 0}=t := rfl
  have hCall := embedProgram_execute successorCode capacityProgram [] .halt
    (4*Nat.clog 4 (e+1)+4) {t with pc := 0} result hRun
  rw [hStart] at hCall
  have hSetup := setup_execute e initial hpc hE
  let final := relocateState successorCode.length result
  have hFull : execute strictCapacityProgram (2+(4*Nat.clog 4 (e+1)+4)) initial=some final := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  have hPower : result.indices 102=4^(Nat.clog 4 (e+1)) := by rw [hSquare,hSide,side_square]
  have hBound : result.indices 102 ≤ 4*max 1 e := by
    rw [hPower]
    by_cases he : e=0
    · rw [he]
      norm_num
    · have hLarge : 1 < e+1 := by omega
      have hPred := Nat.pow_pred_clog_lt_self (by decide : 1 < (4:ℕ)) hLarge
      have hD := Nat.clog_pos (by decide : 1 < (4:ℕ)) hLarge
      have hSucc : Nat.clog 4 (e+1)=(Nat.clog 4 (e+1)).pred+1 := (Nat.succ_pred_eq_of_pos hD).symm
      rw [hSucc,pow_succ,Nat.max_eq_right (by omega : 1 ≤ e)]
      omega
  refine ⟨final,?_,?_,?_,hSide,hSquare,?_,hPositive,hBound,?_,hMemory,hRegisters,?_⟩
  · simpa only [show 4*Nat.clog 4 (e+1)+6=2+(4*Nat.clog 4 (e+1)+4) by omega] using hFull
  · exact embedProgram_halt_target successorCode capacityProgram [] .halt result hHalt
  · change successorCode.length+result.pc=8
    rw [hPc]
    rfl
  · change e < result.indices 102
    omega
  · exact (hIndices 105 (by decide) (by decide) (by decide)).trans (by simp [t,ready])
  · intro i h100 h101 h102 h104 h105
    exact (hIndices i h100 h101 h102).trans (by simp [t,ready,Function.update_of_ne h104,Function.update_of_ne h105])

theorem strictCapacityProgram_in_caller (before after : Program) (stop : Instruction)
    (e : ℕ) (initial : MachineState) (hpc : initial.pc=before.length) (hE : initial.indices 105=e) :
    ∃ final, execute (embedProgram before strictCapacityProgram after stop)
        (4*Nat.clog 4 (e+1)+6) initial=some final ∧
      (embedProgram before strictCapacityProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+8 ∧ final.indices 100=2^(Nat.clog 4 (e+1)) ∧
      final.indices 102=final.indices 100*final.indices 100 ∧
      e < final.indices 102 ∧ 0 < final.indices 100 ∧ final.indices 102 ≤ 4*max 1 e ∧
      final.indices 105=e+1 ∧ final.memory=initial.memory ∧ final.registers=initial.registers ∧
      (∀ i, i≠100 → i≠101 → i≠102 → i≠104 → i≠105 → final.indices i=initial.indices i) := by
  obtain ⟨result,hRun,hHalt,hPc,hSide,hSquare,hCover,hPositive,hUpper,hInput,hMemory,hRegisters,hIndices⟩ :=
    strictCapacityProgram_correct e {initial with pc := 0} rfl hE
  have hStart : relocateState before.length {initial with pc := 0}=initial := by
    change {initial with pc := before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before strictCapacityProgram after stop
    (4*Nat.clog 4 (e+1)+6) {initial with pc := 0} result hRun
  rw [hStart] at hCall
  exact ⟨relocateState before.length result,hCall,
    embedProgram_halt_target before strictCapacityProgram after stop result hHalt,
    congrArg (before.length+·) hPc,hSide,hSquare,hCover,hPositive,hUpper,hInput,hMemory,hRegisters,hIndices⟩

end NLABrentKungStrictCapacity
