module

public import SpectralRegularisation.Implementation.StructuredInverseBlockJoinPrepareWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseBlockJoinCrop
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseBlockJoinProgram NLAStructuredInverseBlockJoinSetup NLAStructuredInverseBlockJoinCopy
  NLAPositiveInverseOperations NLAPositiveInverseLayout NLAMatrixMemoryRefinement

theorem crop_arguments_values (d : Data) (s : MachineState)
    (h : Controls (d.n+d.n) d.n 0 d.scratch 0 0 s) (hi : Inputs d s) :
    (run cropArguments {s with pc := 0}).indices 0 = 2*(d.n+d.n)*(d.n+d.n) ∧
      (run cropArguments {s with pc := 0}).indices 15 = output d.scratch (d.n+d.n) ∧
      (run cropArguments {s with pc := 0}).indices 16 = d.output := by
  simp [cropArguments,NLAUniformPositiveInverseProgram.slotAssignments,run,applyAssignment,value,destination,
    h.dimension,h.two,h.zero,h.base,h.square,hi.output_eq,output,slot,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem crop_trace (d : Data) (s : MachineState)
    (h : Controls (d.n+d.n) d.n 0 d.scratch 0 0 s) (hi : Inputs d s)
    (hBefore : d.output+2*(d.n+d.n)*(d.n+d.n) ≤ d.scratch) :
    ∃ ticks final, ChainExecution [program cropArguments,copyWordsProgram] s ticks final ∧
      ticks ≤ 12*(d.n+d.n)*(d.n+d.n)+14 ∧
      readMatrix final.memory d.output (d.n+d.n) = readMatrix s.memory (output d.scratch (d.n+d.n)) (d.n+d.n) ∧
      (∀ x, x < d.output ∨ d.output+2*(d.n+d.n)*(d.n+d.n) ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4500 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let ready := run cropArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct cropArguments {s with pc := 0} rfl
  have hArgs := crop_arguments_values d s h hi
  have hArgsFrame (i : ℕ) (hI : 4500 ≤ i) : ready.indices i = s.indices i := by
    apply run_index_outside
    simp [cropArguments,NLAUniformPositiveInverseProgram.slotAssignments,destination]
    omega
  have hSeparate : d.output+2*(d.n+d.n)*(d.n+d.n) ≤ output d.scratch (d.n+d.n) :=
    hBefore.trans (by simp [output,slot])
  obtain ⟨t,final,he,hh,hWords,hm,hCount,hiCopy,ht⟩ :=
    copyWordsProgram_correct (2*(d.n+d.n)*(d.n+d.n)) (output d.scratch (d.n+d.n)) d.output
      {ready with pc := 0} rfl hArgs.1 hArgs.2.1 hArgs.2.2 (Or.inl hSeparate)
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  have hValue := NLAStructuredSchurUpdateWords.rectangular_copy_values (d.n+d.n) (d.n+d.n)
    (output d.scratch (d.n+d.n)) d.output ready.memory final.memory hWords
  rw [hmArgs] at hValue
  have hReal := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 t
    {ready with pc := 0} final (by rfl) he
  have tailTrace := ChainExecution.cons copyWordsProgram [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨cropArguments.length+1+(t+1+0),final,
    ChainExecution.cons (program cropArguments) _ s ready final cropArguments.length _ heArgs hhArgs tailTrace,
    ?_,hValue,?_,?_,?_⟩
  · simp only [cropArguments,NLAUniformPositiveInverseProgram.slotAssignments,List.length_append,
      List.length_cons,List.length_nil] at *
    nlinarith
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi';exact (hiCopy i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hReal i hi').trans (congrFun hrArgs i)

end NLAStructuredInverseBlockJoinCrop
