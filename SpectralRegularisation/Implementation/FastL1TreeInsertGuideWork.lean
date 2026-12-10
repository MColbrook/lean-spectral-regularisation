module

public import SpectralRegularisation.Implementation.FastL1TreeInsertCompareWork

@[expose] public section

/-! Actual constant-work child selection, including explicit empty flags.
All coordinate and original-label comparisons remain ordinary REAL ops. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertGuide
open DeterministicSpectralRegularisation NLAFastL1TreeInsertProgram NLAFastL1TreeInsertCompare

def guideOutput (s : MachineState) : MachineState :=
  let r:=guideReady s
  if r.registers 13<r.registers 10 then
    let b:=boundaryReady {r with pc:=50}
    if leftTest b then leftState b else rightState b
  else rightState r

@[reducible]
def goLeft (s : MachineState) : Prop:=
  0<s.memory (s.indices 114500+9*(2*s.indices 114502+1)) ∧
    (s.registers 14<s.memory (s.indices 114500+9*(2*s.indices 114502+1)+1) ∨
      s.registers 14=s.memory (s.indices 114500+9*(2*s.indices 114502+1)+1) ∧
        s.registers 7 ≤ s.memory (s.indices 114500+9*(2*s.indices 114502+1)+2))

theorem guide_pc (s : MachineState) : (guideOutput s).pc=5 := by
  dsimp only [guideOutput]
  split_ifs <;> rfl

theorem guide_execute (s : MachineState) (hp : s.pc=42)
    (hz : s.indices 114510=0) (ho : s.indices 114511=1)
    (ht : s.indices 114512=2) (hn : s.indices 114513=9) :
    ∃ ticks,execute insertProgram ticks s=some (guideOutput s) ∧ ticks ≤ 16 := by
  have hSetup:=guide_setup_execute s hp ho ht hn
  have hzReady : (guideReady s).indices 114510=0:=by simpa [guideReady] using hz
  have hoReady : (guideReady s).indices 114511=1:=by simpa [guideReady] using ho
  by_cases h : (guideReady s).registers 13<(guideReady s).registers 10
  · have hFlag:=nonempty_left_execute (guideReady s) rfl h
    have hLoad:=boundary_execute {guideReady s with pc:=50} rfl hoReady
    have hzLoaded : (boundaryReady {guideReady s with pc:=50}).indices 114510=0:=by
      simpa [boundaryReady] using hzReady
    obtain ⟨t,hCompare,hTime⟩:=comparison_execute (boundaryReady {guideReady s with pc:=50}) rfl hzLoaded
    refine ⟨7+1+4+t,?_,by omega⟩
    rw [show 7+1+4+t=7+(1+(4+t)) by omega,execute_add,hSetup,Option.bind_some,
      execute_add,hFlag,Option.bind_some,execute_add,hLoad,Option.bind_some]
    simpa only [guideOutput,if_pos h] using hCompare
  · refine ⟨9,?_,by decide⟩
    rw [show (9:ℕ)=7+2 by decide,execute_add,hSetup,Option.bind_some]
    simpa only [guideOutput,if_neg h] using empty_left_execute (guideReady s) rfl hzReady h

theorem guide_target (s : MachineState) : (guideOutput s).indices 114502=
    if goLeft s then 2*s.indices 114502+1 else 2*s.indices 114502+2 := by
  dsimp only [guideOutput]
  have hFlag : (guideReady s).registers 13<(guideReady s).registers 10 ↔
      0<s.memory (s.indices 114500+9*(2*s.indices 114502+1)):=by simp [guideReady]
  have hTest : leftTest (boundaryReady {guideReady s with pc:=50}) ↔
      s.registers 14<s.memory (s.indices 114500+9*(2*s.indices 114502+1)+1) ∨
        s.registers 14=s.memory (s.indices 114500+9*(2*s.indices 114502+1)+1) ∧
          s.registers 7 ≤ s.memory (s.indices 114500+9*(2*s.indices 114502+1)+2):=by
    simp [leftTest,boundaryReady,guideReady]
  by_cases hA : 0<s.memory (s.indices 114500+9*(2*s.indices 114502+1))
  · have hf:=hFlag.mpr hA
    by_cases hB : s.registers 14<s.memory (s.indices 114500+9*(2*s.indices 114502+1)+1) ∨
        s.registers 14=s.memory (s.indices 114500+9*(2*s.indices 114502+1)+1) ∧
          s.registers 7 ≤ s.memory (s.indices 114500+9*(2*s.indices 114502+1)+2)
    · have hb:=hTest.mpr hB
      have hg : goLeft s:=⟨hA,hB⟩
      rw [if_pos hf,if_pos hb,if_pos hg]
      simp [leftState,boundaryReady,guideReady]
    · have hb : ¬leftTest (boundaryReady {guideReady s with pc:=50}):=fun h=>hB (hTest.mp h)
      have hg : ¬goLeft s:=fun h=>hB h.2
      rw [if_pos hf,if_neg hb,if_neg hg]
      simp [rightState,boundaryReady,guideReady,Nat.add_assoc]
  · have hf : ¬(guideReady s).registers 13<(guideReady s).registers 10:=fun h=>hA (hFlag.mp h)
    have hg : ¬goLeft s:=fun h=>hA h.1
    rw [if_neg hf,if_neg hg]
    simp [rightState,guideReady,Nat.add_assoc]

theorem guide_memory (s : MachineState) : (guideOutput s).memory=s.memory := by
  dsimp only [guideOutput]
  split_ifs <;> rfl

end NLAFastL1TreeInsertGuide
end
