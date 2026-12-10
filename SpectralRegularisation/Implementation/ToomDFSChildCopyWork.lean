module

/- Actual child-input materialization in the fixed rank-loop controller. -/
public import SpectralRegularisation.Implementation.ToomDFSEvaluationWork

@[expose] public section

noncomputable section
namespace NLAToomDFSChildCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARealRegisterFrames
open NLAToomDFSController NLAToomDFSCall NLAToomStridedGather

theorem childCopy_values (second : Bool) (s : MachineState) :
    (run (childCopyAssignments second) s).indices 0 = 2*s.indices 66 ∧
    (run (childCopyAssignments second) s).indices 15 =
      s.indices (if second then 72 else 71)+2*s.indices 66*s.indices 65 ∧
    (run (childCopyAssignments second) s).indices 16 =
      s.indices 75+(if second then 2*s.indices 66 else 0) := by
  cases second <;> simp [run,childCopyAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem childCopy_index_frame (second : Bool) (s : MachineState) (r : ℕ) (hr : 64 ≤ r) :
    (run (childCopyAssignments second) s).indices r = s.indices r := by
  apply run_index_outside
  have hWrite : ∀ a ∈ childCopyAssignments second, destination a < 64 := by
    simp [childCopyAssignments,destination]
  intro a ha
  have h := hWrite a ha
  omega

theorem copy_prepare_execution (k : ℕ) (second : Bool) (s : MachineState)
    (hpc : s.pc = address k (if second then 8 else 6)) :
    ∃ final, execute (controller k) 7 s = some final ∧
      final.pc = address k (if second then 9 else 7) ∧
      final.indices 0 = 2*s.indices 66 ∧
      final.indices 15 = s.indices (if second then 72 else 71)+2*s.indices 66*s.indices 65 ∧
      final.indices 16 = s.indices 75+(if second then 2*s.indices 66 else 0) ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ r, 64 ≤ r → final.indices r = s.indices r) := by
  let source : MachineState := {s with pc := 0}
  let prepared := run (childCopyAssignments second) source
  obtain ⟨he,hh,hp⟩ := program_correct (childCopyAssignments second) source rfl
  let final := callResult k (if second then 8 else 6) (if second then 9 else 7) prepared
  have hTrace : execute (controller k) 7 s = some final := by
    have h := execute_call k (if second then 8 else 6) (if second then 9 else 7)
      (program (childCopyAssignments second)) (by cases second <;> decide)
      (by cases second <;> rfl) s prepared hpc 6 he hh
    exact h
  obtain ⟨h0,h15,h16⟩ := childCopy_values second source
  exact ⟨final,hTrace,rfl,h0,h15,h16,run_memory _ _,run_reals _ _,childCopy_index_frame second source⟩

theorem copyWords_real_writes : programRealWritesBelow copyWordsProgram 9 := by
  unfold programRealWritesBelow
  decide

theorem copy_execution (k b next count source destination : ℕ) (hb : b < 28)
    (hBlock : block k b = call k b next copyWordsProgram) (s : MachineState)
    (hpc : s.pc = address k b) (hCount : s.indices 0 = count)
    (hSource : s.indices 15 = source) (hDestination : s.indices 16 = destination)
    (hSeparate : destination+count ≤ source ∨ source+count ≤ destination) :
    ∃ steps final, execute (controller k) steps s = some final ∧ final.pc = address k next ∧
      (∀ i < count, final.memory (destination+i) = s.memory (source+i)) ∧
      (∀ a, a < destination ∨ destination+count ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 9 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 6*count+7 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨steps,result,he,hh,hw,hf,hN,hi,ht⟩ :=
    copyWordsProgram_correct count source destination initial rfl hCount hSource hDestination hSeparate
  have hr := execute_keeps_large_reals copyWordsProgram 9 steps initial result copyWords_real_writes he
  refine ⟨steps+1,callResult k b next result,
    execute_call k b next copyWordsProgram hb hBlock s result hpc steps he hh,rfl,
    hw,hf,hi,hr,by omega⟩

/-- The shared rank guard, both address setups, and both variable-length
    memory-copy loops really materialize a child's two ordinary inputs. -/
theorem child_inputs_execution (k d rank leftBase rightBase childBase : ℕ)
    (s : MachineState) (hpc : s.pc = address k 5) (hD : s.indices 66 = d)
    (hRank : s.indices 65 = rank) (hLimit : s.indices 119 = nodeCount k)
    (hLeft : s.indices 71 = leftBase) (hRight : s.indices 72 = rightBase)
    (hChild : s.indices 75 = childBase) (hRankLt : rank < nodeCount k)
    (hSeparateLeft : leftBase+2*d*rank+2*d ≤ childBase)
    (hSeparateRight : rightBase+2*d*rank+2*d ≤ childBase) :
    ∃ steps final, execute (controller k) steps s = some final ∧ final.pc = address k 10 ∧
      (∀ i < 2*d, final.memory (childBase+i) = s.memory (leftBase+2*d*rank+i)) ∧
      (∀ i < 2*d, final.memory (childBase+2*d+i) = s.memory (rightBase+2*d*rank+i)) ∧
      (∀ a, a < childBase ∨ childBase+4*d ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 64 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 9 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 24*d+29 := by
  have hGuardFetch : (controller k)[s.pc]? =
      some (.indexBranchLT 65 119 (address k 6) (address k 23)) := by
    rw [hpc,controller_split k 5 (by decide),←beforeBlocks_length k 5 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks k 5) (afterBlocks k 5)
        (.indexBranchLT 65 119 (address k 6) (address k 23))
  let entered : MachineState := {s with pc := address k 6}
  have hGuard : execute (controller k) 1 s = some entered := by
    simp [execute,step,hGuardFetch,hRank,hLimit,hRankLt,entered]
  obtain ⟨prepL,hePrepL,hpPrepL,hCountL,hSrcL,hDstL,hmPrepL,hvPrepL,hiPrepL⟩ :=
    copy_prepare_execution k false entered rfl
  have hnL : prepL.indices 0 = 2*d := by simpa [entered,hD] using hCountL
  have hsL : prepL.indices 15 = leftBase+2*d*rank := by
    simpa [entered,hLeft,hD,hRank] using hSrcL
  have hdL : prepL.indices 16 = childBase := by simpa [entered,hChild] using hDstL
  obtain ⟨tL,middle,heCopyL,hpMiddle,hwL,hfL,hiCopyL,hvCopyL,htL⟩ :=
    copy_execution k 7 8 (2*d) (leftBase+2*d*rank) childBase (by decide) rfl prepL
      hpPrepL hnL hsL hdL (Or.inr hSeparateLeft)
  have middleIndex (r : ℕ) (hr : 64 ≤ r) : middle.indices r = s.indices r :=
    (hiCopyL r (by omega)).trans (hiPrepL r hr)
  obtain ⟨prepR,hePrepR,hpPrepR,hCountR,hSrcR,hDstR,hmPrepR,hvPrepR,hiPrepR⟩ :=
    copy_prepare_execution k true middle hpMiddle
  have hnR : prepR.indices 0 = 2*d := by
    rw [hCountR,middleIndex 66 (by decide),hD]
  have hsR : prepR.indices 15 = rightBase+2*d*rank := by
    simpa only [ite_true,middleIndex 72 (by decide),middleIndex 66 (by decide),
      middleIndex 65 (by decide),hRight,hD,hRank] using hSrcR
  have hdR : prepR.indices 16 = childBase+2*d := by
    simpa only [ite_true,middleIndex 75 (by decide),middleIndex 66 (by decide),hChild,hD] using hDstR
  obtain ⟨tR,final,heCopyR,hpFinal,hwR,hfR,hiCopyR,hvCopyR,htR⟩ :=
    copy_execution k 9 10 (2*d) (rightBase+2*d*rank) (childBase+2*d) (by decide) rfl prepR
      hpPrepR hnR hsR hdR (Or.inr (by omega))
  have hTrace : execute (controller k) (1+7+tL+7+tR) s = some final := by
    rw [execute_add,execute_add,execute_add,execute_add,hGuard,Option.bind_some,
      hePrepL,Option.bind_some,heCopyL,Option.bind_some,hePrepR,Option.bind_some,heCopyR]
  refine ⟨1+7+tL+7+tR,final,hTrace,hpFinal,?_,?_,?_,?_,?_,by omega⟩
  · intro i hi
    rw [hfR (childBase+i) (Or.inl (by omega)),congrFun hmPrepR _,hwL i hi,congrFun hmPrepL _]
  · intro i hi
    rw [hwR i hi,congrFun hmPrepR _,hfL _ (Or.inl (by omega)),congrFun hmPrepL _]
  · intro a ha
    rw [hfR a (by omega),congrFun hmPrepR a,hfL a (by omega),congrFun hmPrepL a]
  · intro r hr
    exact (hiCopyR r (by omega)).trans ((hiPrepR r hr).trans (middleIndex r hr))
  · intro r hr
    exact (hvCopyR r hr).trans ((congrFun hvPrepR r).trans ((hvCopyL r hr).trans (congrFun hvPrepL r)))

end NLAToomDFSChildCopy
