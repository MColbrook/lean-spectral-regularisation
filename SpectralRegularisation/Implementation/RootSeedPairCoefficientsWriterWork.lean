module

public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsTraceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairCoefficients
open DeterministicSpectralRegularisation

structure WriterOutput (s f : MachineState) : Prop where
  memory : f.memory=s.memory
  indices : f.indices=s.indices
  registers : ∀r, (r < 60 ∨ 79 ≤ r) → f.registers r=s.registers r
  left : coefficients f.registers 60=if s.registers 16=0 then 1 else leftValues s.registers
  right : coefficients f.registers 68=if s.registers 16=0 then 1 else rightValues s.registers

theorem coefficientProgram_correct (s : MachineState) (hpc : s.pc=0)
    (hSafe : s.registers 16=0 ∨ s.registers 9 ≠ 0) :
    ∃t f,execute coefficientProgram t s=some f ∧ Halted coefficientProgram f ∧
      t ≤ 20 ∧ WriterOutput s f := by
  by_cases hz : s.registers 16=0
  · obtain ⟨he,hh⟩:=zero_execute s hpc hz
    obtain ⟨hm,hi,hr,hL,hR⟩:=zero_data s
    exact ⟨18,zeroResult s,he,hh,by decide,hm,hi,hr,by simpa [hz] using hL,by simpa [hz] using hR⟩
  · have hq : s.registers 9 ≠ 0:=hSafe.resolve_left hz
    obtain ⟨he,hh⟩:=positive_execute s hpc hz hq
    obtain ⟨hm,hi,hr,hL,hR⟩:=positive_data s
    exact ⟨20,positiveResult s,he,hh,by decide,hm,hi,hr,by simpa [hz] using hL,by simpa [hz] using hR⟩

theorem safe_after_normalisation {s u : MachineState} (h : NLARootPairNormalisation.Output s u) :
    u.registers 16=0 ∨ u.registers 9 ≠ 0 := by
  by_cases hc : u.registers 4=0
  · exact Or.inl (by rw [h.flag,if_pos hc])
  · right
    have hNonnegative : 0 ≤ NLARootPairNormalisation.pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
      unfold NLARootPairNormalisation.pairScale
      positivity
    have hPositive : 0 < NLARootPairNormalisation.pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
      by_contra hnot
      have heq : NLARootPairNormalisation.pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3)=0 := by linarith
      exact hc (h.scale.trans heq)

    have hBounds:=NLAPairScaleArithmetic.grouped_spec (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) hPositive
    have hq : 1 ≤ u.registers 9 := by
      rw [h.squareSum]
      exact hBounds.1
    linarith

end NLARootSeedPairCoefficients
end
