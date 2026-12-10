module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootDyadicNormRootWork
public import SpectralRegularisation.Implementation.RootReciprocalRefinementPhasesWork
public import SpectralRegularisation.Implementation.RootComputedNewtonRootWork
public import SpectralRegularisation.Implementation.RootReciprocalSqrtCountWork

@[expose] public section

/-! Complete positive-scalar reciprocal norm refinement. The literal43-entry
program calibrates x, performs a guarded reciprocal, computes its Newton
iteration count from raw bits and executes the refinement. The range witness
p is a proof parameter only. A vector caller must compute x and its p bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt
open DeterministicSpectralRegularisation

structure RefinementResult (bits : ℕ) (initial final : MachineState) : Prop where
  bits_eq : final.indices 84003=bits
  input_eq : final.registers 0=initial.registers 0
  positive : 0 < final.registers 1
  residual_nonneg : 0 ≤ residual (initial.registers 0) (final.registers 1)
  residual_small : residual (initial.registers 0) (final.registers 1) ≤ (1/2:ℝ)^bits
  memory_eq : final.memory=initial.memory
  index_frame : ∀ i, 84006 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i, 8 ≤ i → final.registers i=initial.registers i

theorem refinementProgram_correct (p bits : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hbits : initial.indices 84003=bits)
    (hx : 0 < initial.registers 0)
    (hu : initial.registers 0 ≤ (4:ℝ)^p) (hl : 1 ≤ (4:ℝ)^p*initial.registers 0) :
    ∃ ticks final, execute refinementProgram ticks initial=some final ∧
      Halted refinementProgram final ∧ final.pc=42 ∧
      ticks ≤ 8*p+11*Nat.clog 2 (bits+1)+43 ∧ RefinementResult bits initial final := by
  obtain ⟨tn,s,hn,hat,hsPc,ht,hs⟩ :=
    NLARootDyadicNormEstimate.normProgram_in_caller [] refinementAfter (.copy 0 0 16)
      p initial hp hx hu hl
  change execute refinementProgram tn initial=some s at hn
  have hret := refinement_return s (by simpa using hsPc)
  let inv := reciprocalReady {s with pc:=16}
  have hinv := refinement_reciprocal {s with pc:=16} rfl (ne_of_gt hs.scale_positive)
  have hbitsInv : inv.indices 84003=bits := by
    change s.indices 84003=bits
    rw [hs.indices_preserved]
    exact hbits
  have hxInv : inv.registers 0=initial.registers 0 := by
    simpa [inv,reciprocalReady] using hs.input_preserved
  let d := s.registers 1
  have hd : 0 < d := hs.scale_positive
  have hyInv : inv.registers 1=d⁻¹ := by simp [inv,d,reciprocalReady]
  have hwindow : initial.registers 0 ≤ d^2 ∧ d^2 ≤ 4*initial.registers 0 := by
    have hb := hs.bounds
    rw [hs.square] at hb
    exact hb
  obtain ⟨final,hce,hct,hpc,hcr⟩ :=
    computedNewtonProgram_in_caller refinementBefore [] .halt bits inv rfl hbitsInv
  rw [←refinementProgram_as_newton] at hce hct
  have hyFinal : final.registers 1=
      iterate (initial.registers 0) d⁻¹ (iterationCount bits) := by
    rw [hcr.value_eq,hxInv,hyInv]
  have hcal := calibrated_iterate (initial.registers 0) d hd hwindow.1 hwindow.2
    (iterationCount bits)
  have hprec := calibrated_precision (initial.registers 0) d hd hwindow.1 hwindow.2
    bits (iterationCount bits) (iterationCount_sufficient bits)
  have he1 := NLAScalarTrialSelector.execute_trans refinementProgram tn 1
    initial s {s with pc:=16} hn hret
  have he2 := NLAScalarTrialSelector.execute_trans refinementProgram (tn+1) 2
    initial {s with pc:=16} inv he1 hinv
  have he3 := NLAScalarTrialSelector.execute_trans refinementProgram (tn+1+2)
    (11*Nat.clog 2 (bits+1)+31) initial inv final he2 hce
  refine ⟨(tn+1+2)+(11*Nat.clog 2 (bits+1)+31),final,he3,hct,
    by simpa [refinementBefore_length] using hpc,by omega,?_⟩
  refine ⟨hcr.bits_eq,hcr.input_eq.trans hxInv,?_,?_,?_,
    hcr.memory_eq.trans hs.memory_preserved,?_,?_⟩
  · rw [hyFinal]
    exact hcal.1
  · rw [hyFinal]
    exact hprec.1
  · rw [hyFinal]
    exact hprec.2
  · intro i hi
    exact (hcr.index_frame i hi).trans
      (congrArg (fun f : ℕ→ℕ => f i) hs.indices_preserved)
  · intro i hi
    have hei : inv.registers i=s.registers i := by
      simp [inv,reciprocalReady,show i≠1 by omega,show i≠3 by omega]
    exact (hcr.real_frame i (by omega)).trans (hei.trans (hs.real_frame i hi))

theorem refinementProgram_terminates (bits : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hbits : initial.indices 84003=bits)
    (hx : 0 < initial.registers 0) :
    ∃ ticks final, execute refinementProgram ticks initial=some final ∧
      Halted refinementProgram final ∧ final.pc=42 ∧ RefinementResult bits initial final := by
  obtain ⟨p,hu,hl⟩ := NLARootDyadicNormEstimate.exists_dyadic_window (initial.registers 0) hx
  obtain ⟨ticks,final,he,hh,hpc,ht,hr⟩ :=
    refinementProgram_correct p bits initial hp hbits hx hu hl
  exact ⟨ticks,final,he,hh,hpc,hr⟩

theorem refinementProgram_in_caller (before after : Program) (stop : Instruction)
    (p bits : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hbits : s.indices 84003=bits) (hx : 0 < s.registers 0)
    (hu : s.registers 0 ≤ (4:ℝ)^p) (hl : 1 ≤ (4:ℝ)^p*s.registers 0) :
    ∃ ticks final, execute (embedProgram before refinementProgram after stop) ticks s=some final ∧
      (embedProgram before refinementProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+42 ∧ ticks ≤ 8*p+11*Nat.clog 2 (bits+1)+43 ∧
      RefinementResult bits s final := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,f,he,hh,hpc,ht,hr⟩ :=
    refinementProgram_correct p bits initial rfl hbits hx hu hl
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hec := embedProgram_execute before refinementProgram after stop ticks initial f he
  rw [hs] at hec
  refine ⟨ticks,relocateState before.length f,hec,
    embedProgram_halt_target before refinementProgram after stop f hh,
    congrArg (before.length+·) hpc,ht,?_⟩
  exact ⟨hr.bits_eq,hr.input_eq,hr.positive,hr.residual_nonneg,hr.residual_small,
    hr.memory_eq,hr.index_frame,hr.real_frame⟩

end NLARootReciprocalSqrt
end
