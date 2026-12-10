module

public import SpectralRegularisation.Implementation.RootPairScalingExecutionWork
public import SpectralRegularisation.Implementation.PairScaleArithmeticWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairScaling
open DeterministicSpectralRegularisation

structure Output (initial final : MachineState) extends Values initial final : Prop where
  nonnegative : 0 ≤ final.registers 4
  zero_iff : final.registers 4=0 ↔ initial.registers 0=0 ∧ initial.registers 1=0 ∧
    initial.registers 2=0 ∧ initial.registers 3=0
  energy : ((initial.registers 0)^2+(initial.registers 1)^2)+
    ((initial.registers 2)^2+(initial.registers 3)^2)=(final.registers 4)^2*final.registers 9
  normalised : 0 < final.registers 4 → 1 ≤ final.registers 9 ∧ final.registers 9 ≤ 4

theorem Output.zero_branch {s f : MachineState} (h : Output s f) (hc : f.registers 4=0) :
    f.registers 16=0 ∧
    (s.registers 0=0 ∧ s.registers 1=0 ∧ s.registers 2=0 ∧ s.registers 3=0) ∧
    f.registers 5=0 ∧ f.registers 6=0 ∧ f.registers 7=0 ∧ f.registers 8=0 ∧ f.registers 9=0 := by
  refine ⟨?_,h.zero_iff.mp hc,?_,?_,?_,?_,?_⟩
  · simpa only [hc,ite_true] using h.flag
  · simp only [h.scaled0,hc,div_zero]
  · simp only [h.scaled1,hc,div_zero]
  · simp only [h.scaled2,hc,div_zero]
  · simp only [h.scaled3,hc,div_zero]
  · norm_num [h.squareSum,h.scaled0,h.scaled1,h.scaled2,h.scaled3,hc]

theorem Values.toOutput {s f : MachineState} (h : Values s f) : Output s f := by
  have hNN : 0 ≤ f.registers 4 := by
    rw [h.scale]
    exact NLAPairScaleArithmetic.scale_nonnegative _ _ _ _
  have hZ : f.registers 4=0 ↔ s.registers 0=0 ∧ s.registers 1=0 ∧
      s.registers 2=0 ∧ s.registers 3=0 := by
    rw [h.scale]
    exact NLAPairScaleArithmetic.scale_zero_iff _ _ _ _
  have hq : f.registers 9=
      (((s.registers 0/max (max |s.registers 0| |s.registers 1|) (max |s.registers 2| |s.registers 3|))^2+
        (s.registers 1/max (max |s.registers 0| |s.registers 1|) (max |s.registers 2| |s.registers 3|))^2)+
       ((s.registers 2/max (max |s.registers 0| |s.registers 1|) (max |s.registers 2| |s.registers 3|))^2+
        (s.registers 3/max (max |s.registers 0| |s.registers 1|) (max |s.registers 2| |s.registers 3|))^2)) := by
    rw [h.squareSum,h.scaled0,h.scaled1,h.scaled2,h.scaled3,h.scale]
  refine ⟨h,hNN,hZ,?_,?_⟩
  · by_cases hc : f.registers 4=0
    · obtain ⟨ha,hb,hd,he⟩:=hZ.mp hc
      norm_num [ha,hb,hd,he,hc]
    · have hp : 0 < f.registers 4 := lt_of_le_of_ne hNN (Ne.symm hc)
      have hm : 0 < max (max |s.registers 0| |s.registers 1|)
          (max |s.registers 2| |s.registers 3|) := by simpa only [h.scale] using hp
      have hg := (NLAPairScaleArithmetic.grouped_spec
        (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) hm).2.2
      simpa only [h.scale,hq] using hg
  · intro hp
    have hm : 0 < max (max |s.registers 0| |s.registers 1|)
        (max |s.registers 2| |s.registers 3|) := by simpa only [h.scale] using hp
    obtain ⟨hlo,hhi,_⟩:=NLAPairScaleArithmetic.grouped_spec
      (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) hm
    simpa only [hq] using And.intro hlo hhi

theorem scalingProgram_correct_with_quality (s : MachineState) (hpc : s.pc=0) :
    ∃ ticks final,execute scalingProgram ticks s=some final ∧
      Halted scalingProgram final ∧ ticks ≤ 38 ∧ Output s final := by
  obtain ⟨t,f,hr,hh,ht,hv⟩:=scalingProgram_correct s hpc
  exact ⟨t,f,hr,hh,ht,hv.toOutput⟩

theorem scalingProgram_in_caller_with_quality (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) :
    ∃ ticks final,execute (embedProgram before scalingProgram after stop) ticks s=some final ∧
      (embedProgram before scalingProgram after stop)[final.pc]?=some stop ∧
      ticks ≤ 38 ∧ Output s final := by
  obtain ⟨t,f,hr,hh,ht,hv⟩:=scalingProgram_in_caller before after stop s hpc
  exact ⟨t,f,hr,hh,ht,hv.toOutput⟩

end NLARootPairScaling
end
