module

public import SpectralRegularisation.Implementation.FastL1TreeConstructorRootWork
public import SpectralRegularisation.Implementation.FastL1SweepRootWork

@[expose] public section

/-! The two complete physical components in arbitrary fixed caller
contexts. Relocation preserves all checked clocks and memory meanings. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1PhysicalComponentCaller
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TopTwoCellData NLAFastL1TreeParentLoopData NLAFastL1TreeMeaning
  NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates NLAFastL1SweepOutputMath NLAFastL1SweepSourceModel

theorem constructor_in_caller (before after : Program) (stop : Instruction)
    (xs : List Record) (P source treeBase : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hParams : NLAFastL1TreeConstructorZero.Params xs.length P source treeBase s) (hSize : xs.length ≤ P)
    (hRead : ReadsRows s.memory source xs)
    (hSep : treeBase+9*(2*P-1) ≤ source ∨ source+3*xs.length ≤ treeBase) :
    ∃ ticks final,execute (embedProgram before NLAFastL1TreeConstructorProgram.constructorProgram after stop) ticks s=some final ∧
      (embedProgram before NLAFastL1TreeConstructorProgram.constructorProgram after stop)[final.pc]?=some stop ∧
      NLAFastL1TreeConstructorZero.Params xs.length P source treeBase final ∧ ReadsRows final.memory source xs ∧
      Boundaries P xs treeBase 0 final.memory ∧
      (∀ (f : ℕ → ℝ) i,i<2*P-1 → Cell final.memory (treeBase+9*i) f none none) ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*P-1) ≤ a → final.memory a=s.memory a) ∧
      (∀ i,NLAFastL1TreeConstructorZero.KeptIndex i → final.indices i=s.indices i) ∧
      (∀ i,5 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 100*P+14*xs.length+46 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hParamsF,hReadF,hBound,hEmpty,hOutside,hI,hR,ht⟩:=
    NLAFastL1TreeConstructorRoot.constructorProgram_correct xs P source treeBase initial rfl {hParams with} hSize hRead hSep
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before NLAFastL1TreeConstructorProgram.constructorProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before NLAFastL1TreeConstructorProgram.constructorProgram after stop result hh,
    {hParamsF with},hReadF,hBound,hEmpty,hOutside,hI,hR,ht⟩

theorem sweep_in_caller (before after : Program) (stop : Instruction)
    (n xBase outBase treeBase D source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hModel : Model n source original sx sy xs ys xLabels yLabels)
    (hInputs : NLAFastL1SweepData.Inputs n xBase outBase treeBase D s) (hRead : ReadsRows s.memory xBase xs)
    (hBound : Boundaries (2^D) ys treeBase 0 s.memory)
    (hEmpty : Full D n treeBase yLabels (score original source sx sy) ∅ s.memory) (hSize : n ≤ 2^D)
    (hSepXTree : xBase+3*n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ xBase)
    (hSepOutTree : outBase+n ≤ treeBase ∨ treeBase+9*(2*2^D-1) ≤ outBase)
    (hSepOutX : outBase+n ≤ xBase ∨ xBase+3*n ≤ outBase) :
    ∃ ticks final,execute (embedProgram before NLAFastL1SweepProgram.sweepProgram after stop) ticks s=some final ∧
      (embedProgram before NLAFastL1SweepProgram.sweepProgram after stop)[final.pc]?=some stop ∧
      (∀ q,q<n → Result (score original source sx sy) (fun t=>s.memory (outBase+t))
        (candidates n source original sx sy) q (final.memory (outBase+q))) ∧
      (∀ a,(a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a) → (a<outBase ∨ outBase+n ≤ a) → final.memory a=s.memory a) ∧
      (∀ r,NLAFastL1SweepAudit.KeptIndex r → final.indices r=s.indices r) ∧
      (∀ r,24 ≤ r → final.registers r=s.registers r) ∧
      final.registers 20=s.registers 20 ∧ final.registers 21=s.registers 21 ∧ final.registers 22=s.registers 22 ∧
      ticks ≤ n*(96*D+118)+10 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hResult,hOutside,hI,hR,hTwenty,hTwentyOne,hTwentyTwo,ht⟩:=
    NLAFastL1SweepRoot.sweepProgram_correct n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels initial rfl
      hModel {hInputs with} hRead hBound hEmpty hSize hSepXTree hSepOutTree hSepOutX
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before NLAFastL1SweepProgram.sweepProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before NLAFastL1SweepProgram.sweepProgram after stop result hh,
    hResult,hOutside,hI,hR,hTwenty,hTwentyOne,hTwentyTwo,ht⟩

end NLAFastL1PhysicalComponentCaller
end
