module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.RootComputedNewtonPhasesWork
public import SpectralRegularisation.Implementation.RootReciprocalSqrtRootWork
public import SpectralRegularisation.Implementation.RootReciprocalSqrtCountWork

@[expose] public section

/-! Actual computation of the Newton count and the requested residual precision.
Only a raw bits input is supplied. No log or square-root opcode is added. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt
open DeterministicSpectralRegularisation

structure ComputedResult (bits : ℕ) (initial final : MachineState) : Prop where
  bits_eq : final.indices 84003=bits
  count_eq : final.indices 84000=iterationCount bits
  counter_eq : final.indices 84001=iterationCount bits
  one_eq : final.indices 84002=1
  input_eq : final.registers 0=initial.registers 0
  value_eq : final.registers 1=
    iterate (initial.registers 0) (initial.registers 1) (iterationCount bits)
  memory_eq : final.memory=initial.memory
  index_frame : ∀ i, 84006 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i, 6 ≤ i → final.registers i=initial.registers i

theorem computedNewtonProgram_correct (bits : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hbits : initial.indices 84003=bits) :
    ∃ final, execute computedNewtonProgram (11*Nat.clog 2 (bits+1)+31) initial=some final ∧
      Halted computedNewtonProgram final ∧ final.pc=24 ∧ ComputedResult bits initial final := by
  let ready := countReady initial
  have hreadyQ : ready.indices 105=bits+1 := by simp [ready,countReady,hbits]
  obtain ⟨c,hce,hat,hcpc,hlevel,hpower,hcover,hpos,hupper,hminimal,hQ,hm,hr,hi⟩ :=
    NLANaturalCeilLog.ceilLogProgram_in_caller countBefore countAfter (.copy 0 0 10)
      (bits+1) ready rfl hreadyQ
  change execute computedNewtonProgram (3*Nat.clog 2 (bits+1)+5) ready=some c at hce
  have hreturn := count_return c (by simpa [countBefore] using hcpc)
  have hchoose := count_choose {c with pc:=10} rfl
  let chosen := countChosen {c with pc:=10}
  have hk : chosen.indices 84000=iterationCount bits := by
    simp [chosen,countChosen,hlevel,iterationCount]
  obtain ⟨final,hne,hnt,hpc,hout⟩ :=
    newtonProgram_in_caller newtonBefore [] .halt (iterationCount bits) chosen rfl hk
  rw [←computedNewtonProgram_as_newton] at hne hnt
  have hchosenReals : chosen.registers=initial.registers := hr
  have hchosenMemory : chosen.memory=initial.memory := hm
  have hchosenBits : chosen.indices 84003=bits := by
    calc
      _ = c.indices 84003 := by simp [chosen,countChosen]
      _ = ready.indices 84003 := hi 84003 (by decide) (by decide) (by decide) (by decide)
      _ = bits := by simpa [ready,countReady] using hbits
  have hchosenFrame : ∀ i, 84006 ≤ i → chosen.indices i=initial.indices i := by
    intro i hiBound
    calc
      _ = c.indices i := by
        simp [chosen,countChosen,show i≠84000 by omega,show i≠84005 by omega]
      _ = ready.indices i := hi i (by omega) (by omega) (by omega) (by omega)
      _ = initial.indices i := by
        simp [ready,countReady,show i≠105 by omega,show i≠84004 by omega]
  refine ⟨final,?_,hnt,by simpa [newtonBefore_length] using hpc,?_⟩
  · have he0 := count_setup initial hp
    have he1 := NLAScalarTrialSelector.execute_trans computedNewtonProgram
      2 (3*Nat.clog 2 (bits+1)+5) initial ready c he0 hce
    have he2 := NLAScalarTrialSelector.execute_trans computedNewtonProgram
      (2+(3*Nat.clog 2 (bits+1)+5)) 1 initial c {c with pc:=10} he1 hreturn
    have he3 := NLAScalarTrialSelector.execute_trans computedNewtonProgram
      ((2+(3*Nat.clog 2 (bits+1)+5))+1) 2 initial {c with pc:=10} chosen he2 hchoose
    have he4 := NLAScalarTrialSelector.execute_trans computedNewtonProgram
      (((2+(3*Nat.clog 2 (bits+1)+5))+1)+2) (8*iterationCount bits+5)
      initial chosen final he3 hne
    have hclock : (((2+(3*Nat.clog 2 (bits+1)+5))+1)+2)+(8*iterationCount bits+5)
        =11*Nat.clog 2 (bits+1)+31 := by
      unfold iterationCount
      omega
    rw [hclock] at he4
    exact he4
  · refine ⟨(hout.index_frame 84003 (by decide) (by decide)).trans hchosenBits,
      hout.count_eq,hout.counter_eq,hout.one_eq,?_,?_,
      hout.memory_eq.trans hchosenMemory,?_,?_⟩
    · exact hout.input_eq.trans (congrArg (fun f : ℕ→ℝ => f 0) hchosenReals)
    · rw [hout.value_eq,hchosenReals]
    · intro i hiBound
      exact (hout.index_frame i (by omega) (by omega)).trans (hchosenFrame i hiBound)
    · intro i hiBound
      exact (hout.real_frame i hiBound).trans
        (congrArg (fun f : ℕ→ℝ => f i) hchosenReals)

theorem computedNewtonProgram_accuracy (bits : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hbits : initial.indices 84003=bits)
    (d : ℝ) (hd : 0 < d)
    (hupper : initial.registers 0 ≤ d^2) (hlower : d^2 ≤ 4*initial.registers 0)
    (hy : initial.registers 1=d⁻¹) :
    ∃ final, execute computedNewtonProgram (11*Nat.clog 2 (bits+1)+31) initial=some final ∧
      Halted computedNewtonProgram final ∧ final.pc=24 ∧ ComputedResult bits initial final ∧
      0 < final.registers 1 ∧ 0 ≤ residual (initial.registers 0) (final.registers 1) ∧
      residual (initial.registers 0) (final.registers 1) ≤ (1/2:ℝ)^bits := by
  obtain ⟨final,he,hh,hpc,hr⟩ := computedNewtonProgram_correct bits initial hp hbits
  refine ⟨final,he,hh,hpc,hr,?_,?_⟩
  · rw [hr.value_eq,hy]
    exact (calibrated_iterate (initial.registers 0) d hd hupper hlower (iterationCount bits)).1
  · rw [hr.value_eq,hy]
    exact calibrated_precision (initial.registers 0) d hd hupper hlower bits
      (iterationCount bits) (iterationCount_sufficient bits)

theorem computedNewtonProgram_in_caller (before after : Program) (stop : Instruction)
    (bits : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hbits : s.indices 84003=bits) :
    ∃ final, execute (embedProgram before computedNewtonProgram after stop)
        (11*Nat.clog 2 (bits+1)+31) s=some final ∧
      (embedProgram before computedNewtonProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+24 ∧ ComputedResult bits s final := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨f,he,hh,hpc,hr⟩ := computedNewtonProgram_correct bits initial rfl hbits
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hec := embedProgram_execute before computedNewtonProgram after stop
    (11*Nat.clog 2 (bits+1)+31) initial f he
  rw [hs] at hec
  refine ⟨relocateState before.length f,hec,
    embedProgram_halt_target before computedNewtonProgram after stop f hh,
    congrArg (before.length+·) hpc,?_⟩
  exact ⟨hr.bits_eq,hr.count_eq,hr.counter_eq,hr.one_eq,hr.input_eq,
    hr.value_eq,hr.memory_eq,hr.index_frame,hr.real_frame⟩

end NLARootReciprocalSqrt
end
