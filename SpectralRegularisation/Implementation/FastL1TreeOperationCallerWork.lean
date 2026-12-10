module

public import SpectralRegularisation.Implementation.FastL1TreeInsertRootWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixRootWork

@[expose] public section

/-! The complete logarithmic insertion and prefix query in arbitrary
fixed caller code. These are relocation proofs, preserving the actual
clocks and frames of the checked subprograms. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeOperationCaller
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeNodes
  NLAFastL1KeyLabelOrder NLAFastL1TreeMeaning NLAFastL1TreeParentLoopData
  NLAFastL1TreeInsertMetadata NLAFastL1MinimumAccumulatorCorrect NLAFastL1TreePrefixMetadata

theorem insert_in_caller (before after : Program) (stop : Instruction)
    (D treeBase g : ℕ) (xs : List Record) (labels : ℕ → ℕ) (f : ℕ → ℝ) (active : Finset ℕ)
    (s : MachineState) (hp : s.pc=before.length) (hScene : Scene xs labels)
    (hSize : xs.length ≤ 2^D) (hg : g<xs.length)
    (hBase : s.indices 114500=treeBase) (hLimit : s.indices 114501=2^D-1)
    (hValue : s.registers 6=f (labels g)) (hLabel : s.registers 7=(labels g:ℝ))
    (hKey : s.registers 14=key (xs.getD g defaultRecord))
    (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hFull : Full D xs.length treeBase labels f active s.memory) :
    ∃ ticks final,execute (embedProgram before NLAFastL1TreeInsertProgram.insertProgram after stop) ticks s=some final ∧
      (embedProgram before NLAFastL1TreeInsertProgram.insertProgram after stop)[final.pc]?=some stop ∧
      Boundaries (2^D) xs treeBase 0 final.memory ∧
      Full D xs.length treeBase labels f (insert (labels g) active) final.memory ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114410 ∨ (114419 ≤ i ∧ i<114502) ∨ 114514 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,14 ≤ i → final.registers i=s.registers i) ∧
      final.registers 6=s.registers 6 ∧ final.registers 7=s.registers 7 ∧ ticks ≤ 44*D+33 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hBoundF,hFullF,hOut,hI,hR,hSix,hSeven,ht⟩:=
    NLAFastL1TreeInsertRoot.insertProgram_correct D treeBase g xs labels f active initial rfl
      hScene hSize hg hBase hLimit hValue hLabel hKey hBound hFull
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before NLAFastL1TreeInsertProgram.insertProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before NLAFastL1TreeInsertProgram.insertProgram after stop result hh,
    hBoundF,hFullF,hOut,hI,hR,hSix,hSeven,ht⟩

theorem prefix_in_caller (before after : Program) (stop : Instruction)
    (D treeBase q : ℕ) (qKey : ℝ) (xs : List Record) (labels : ℕ → ℕ)
    (f : ℕ → ℝ) (active : Finset ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hBase : s.indices 114600=treeBase) (hLimit : s.indices 114601=2^D-1)
    (hLabel : s.registers 7=(q:ℝ)) (hKey : s.registers 14=qKey) (hOrder : xs.Pairwise Earlier)
    (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hFull : Full D xs.length treeBase labels f active s.memory) :
    ∃ ticks final,execute (embedProgram before NLAFastL1TreePrefixProgram.prefixProgram after stop) ticks s=some final ∧
      (embedProgram before NLAFastL1TreePrefixProgram.prefixProgram after stop)[final.pc]?=some stop ∧
      MinimumAt final 12 13 f (activePrefix xs 0 D labels active q qKey) ∧ final.memory=s.memory ∧
      (∀ i,i<114410 ∨ (114411 ≤ i ∧ i<114421) ∨ (114429 ≤ i ∧ i<114602) ∨ 114615 ≤ i →
        final.indices i=s.indices i) ∧
      (∀ i,18 ≤ i → final.registers i=s.registers i) ∧
      final.registers 7=s.registers 7 ∧ final.registers 14=s.registers 14 ∧ ticks ≤ 41*D+43 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hMin,hMem,hI,hR,hSeven,hFourteen,ht⟩:=
    NLAFastL1TreePrefixRoot.prefixProgram_correct D treeBase q qKey xs labels f active initial rfl
      hBase hLimit hLabel hKey hOrder hBound hFull
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before NLAFastL1TreePrefixProgram.prefixProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before NLAFastL1TreePrefixProgram.prefixProgram after stop result hh,
    hMin,hMem,hI,hR,hSeven,hFourteen,ht⟩

end NLAFastL1TreeOperationCaller
end
