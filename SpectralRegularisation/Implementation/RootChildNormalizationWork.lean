module

public import SpectralRegularisation.Implementation.RootCirclePreparationExecutionWork

@[expose] public section

/-! Actual ordinary factor input to unit-root child input. The centre and
radius are set to 0 and 2 by field instructions. The caller stack pointer is
saved and restored by charged natural assignments; the saved parent frame
below the fresh arena is preserved by the reused forward normalization.
Attribution: the checked Forward52 program and proofs are reused unchanged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootChildNormalization
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLAUniformMatrixScheduler NLARootCircleNormalizationMath

def setupAssignments : List Assignment := [
  .literal 33514 0,.add 33515 5 33514,.add 32000 0 33514,
  .add 32002 15 33514,.add 32003 17 33514]

def centreProgram : Program := [.literal 6100 0 1,.literal 6101 0 2,.literal 6102 2 3,.halt]

def centred (s : MachineState) : MachineState :=
  {s with pc:=3,registers:=Function.update (Function.update (Function.update s.registers 6100 0) 6101 0) 6102 2}

def finishAssignments : List Assignment := [
  .add 0 32000 33514,.add 15 32002 33514,.add 17 32003 33514,
  .add 33513 32003 33514,.add 5 33515 33514]

def sources (radix : ℕ) : List Program := [program setupAssignments,centreProgram,
  NLARootCirclePreparationProgram.preparationProgram radix,program finishAssignments]

def size (radix : ℕ) : ℕ :=
  (NLARootCirclePreparationProgram.preparationProgram radix).length+16

def normalizationProgram (radix : ℕ) : Program := chainCode (sources radix) 0 (size radix)++[.halt]

def privateIndices : List ℕ := NLARootCirclePreparationData.indexScratch++[32000,32002,32003,33513,33514,33515]

theorem normalization_length (radix : ℕ) :
    (normalizationProgram radix).length=(NLARootCirclePreparationProgram.preparationProgram radix).length+17 := by
  simp [normalizationProgram,chainCode_length,sources,program_length,setupAssignments,
    finishAssignments,centreProgram]
  omega

theorem normalization_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=size radix) :
    Halted (normalizationProgram radix) s := by
  have hSize : (chainCode (sources radix) 0 (size radix)).length=size radix := by
    simp [chainCode_length,sources,size,program_length,setupAssignments,finishAssignments,centreProgram]
    omega
  have h:=instruction_at_prefix (chainCode (sources radix) 0 (size radix)) [] .halt
  rw [hSize] at h
  simpa only [Halted,normalizationProgram,hpc] using h

theorem centre_execute (s : MachineState) (hpc : s.pc=0) :
    execute centreProgram 3 s=some (centred s) ∧ Halted centreProgram (centred s) := by
  constructor
  · simp [execute,step,centreProgram,centred,hpc]
  · rfl

theorem centre_frame (s : MachineState) (i : ℕ) (hi : 6200 ≤ i) :
    (centred s).registers i=s.registers i := by
  simp [centred,Function.update_of_ne (by omega : i≠6100),
    Function.update_of_ne (by omega : i≠6101),Function.update_of_ne (by omega : i≠6102)]

theorem normalized_two_unit (m : ℕ) (p : ℂ[X]) (hRoots : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 2) :
    ∀ z : ℂ,(normalizedCircle m 0 2 p).IsRoot z → ‖z‖ ≤ 1 := by
  intro z hz
  have h:=hRoots (0+(2:ℂ)*z) ((normalizedCircle_root_iff m 0 2 (by norm_num) p z).mp hz)
  have hNorm : ‖(0:ℂ)+(2:ℂ)*z‖=2*‖z‖ := by simp [norm_mul]
  rw [hNorm] at h
  linarith

theorem setup_values (s : MachineState) :
    (run setupAssignments s).indices 32000=s.indices 0 ∧
      (run setupAssignments s).indices 32002=s.indices 15 ∧
      (run setupAssignments s).indices 32003=s.indices 17 ∧
      (run setupAssignments s).indices 33515=s.indices 5 ∧
      (run setupAssignments s).indices 33514=0 := by
  simp [setupAssignments,run,applyAssignment,value,destination]

theorem assignment_frame (args : List Assignment)
    (hArgs : args=setupAssignments ∨ args=finishAssignments) (s : MachineState)
    (i : ℕ) (hi : 3610 ≤ i) (hOut : i∉privateIndices) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  simp only [privateIndices,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at hOut
  rcases hArgs with rfl|rfl <;> simp [setupAssignments,finishAssignments,destination] <;> omega

theorem normalizationProgram_correct (radix m source arena : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hRoots : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 2) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ j<m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ ticks final,execute (normalizationProgram radix) ticks initial=some final ∧
      Halted (normalizationProgram radix) final ∧ final.pc=size radix ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix m+17 ∧
      final.indices 0=m ∧ final.indices 15=arena ∧
      final.indices 17=NLARootCirclePreparationProgram.workspaceEnd radix m arena ∧
      final.indices 33513=final.indices 17 ∧ final.indices 5=initial.indices 5 ∧
      arena+2*(m+1) ≤ final.indices 17 ∧
      (normalizedCircle m 0 2 p).Monic ∧ (normalizedCircle m 0 2 p).natDegree=m ∧
      (∀ z : ℂ,(normalizedCircle m 0 2 p).IsRoot z → ‖z‖ ≤ 1) ∧
      (∀ j<m+1,readComplex final.memory arena j=(normalizedCircle m 0 2 p).coeff j) ∧
      (∀ x,x < arena ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,3610 ≤ i → i∉privateIndices → final.indices i=initial.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=initial.registers i) := by
  let r1:=run setupAssignments {initial with pc:=0}
  obtain ⟨hRun1,hHalt1,hPc1⟩:=program_correct setupAssignments {initial with pc:=0} rfl
  obtain ⟨hM1,hSource1,hArena1,hTop1,hZero1⟩:=setup_values {initial with pc:=0}
  have hMem1 : r1.memory=initial.memory := run_memory setupAssignments {initial with pc:=0}
  have hReals1 : r1.registers=initial.registers := run_reals setupAssignments {initial with pc:=0}
  let r2:=centred {r1 with pc:=0}
  obtain ⟨hRun2,hHalt2⟩:=centre_execute {r1 with pc:=0} rfl
  obtain ⟨tf,r3,hRun3,hHalt3,hPc3,hClock3,hOutput3⟩:=
    NLARootCirclePreparationExecution.preparationProgram_correct radix m source arena hRadix p 0 2 (by norm_num)
      hMonic hDegree hSeparate {r2 with pc:=0} rfl (hM1.trans hM) (hSource1.trans hSource)
      (hArena1.trans hArena) (by simp [r2,centred,Complex.ext_iff]) (by simp [r2,centred])
      (by intro j hj;change readComplex r1.memory source j=p.coeff j;rw [hMem1];exact hWords j hj)
  have hZero3 : r3.indices 33514=0 :=
    (hOutput3.index_frame 33514 (by decide) (by decide)).trans hZero1
  have hTop3 : r3.indices 33515=initial.indices 5 :=
    (hOutput3.index_frame 33515 (by decide) (by decide)).trans hTop1
  let r4:=run finishAssignments {r3 with pc:=0}
  obtain ⟨hRun4,hHalt4,hPc4⟩:=program_correct finishAssignments {r3 with pc:=0} rfl
  have hMem4 : r4.memory=r3.memory := run_memory finishAssignments {r3 with pc:=0}
  have hReals4 : r4.registers=r3.registers := run_reals finishAssignments {r3 with pc:=0}
  have hFinal : r4.indices 0=m ∧ r4.indices 15=arena ∧
      r4.indices 17=NLARootCirclePreparationProgram.workspaceEnd radix m arena ∧
      r4.indices 33513=r4.indices 17 ∧ r4.indices 5=initial.indices 5 := by
    simp [r4,finishAssignments,run,applyAssignment,value,destination,hZero3,hTop3,
      hOutput3.degree_arg,hOutput3.source_arg,hOutput3.arena_arg]
  let ticks:=5+1+(3+1+(tf+1+(5+1+0)))
  have hTrace : ChainExecution (sources radix) initial ticks r4 :=
    ChainExecution.cons _ _ _ _ _ _ _ hRun1 hHalt1
      (ChainExecution.cons _ _ _ _ _ _ _ hRun2 hHalt2
      (ChainExecution.cons _ _ _ _ _ _ _ hRun3 hHalt3
      (ChainExecution.cons _ _ _ _ _ _ _ hRun4 hHalt4 (ChainExecution.nil r4))))
  let final : MachineState:={r4 with pc:=size radix}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute (normalizationProgram radix) ticks initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] (size radix)
    simpa [normalizationProgram,sources,hInitial,final] using h
  refine ⟨ticks,final,hAll,normalization_halted radix final rfl,rfl,
    by dsimp [ticks];omega,hFinal.1,hFinal.2.1,hFinal.2.2.1,hFinal.2.2.2.1,hFinal.2.2.2.2,?_,
    hOutput3.normal_monic,hOutput3.normal_degree,normalized_two_unit m p hRoots,?_,?_,?_,?_⟩
  · rw [hFinal.2.2.1]
    unfold NLARootCirclePreparationProgram.workspaceEnd
    have hWidth : 2*(m+1) ≤ (10+67*radix)*(m+1) :=
      Nat.mul_le_mul_right (m+1) (by omega : 2 ≤ 10+67*radix)
    omega
  · intro j hj
    change readComplex r4.memory arena j=_
    rw [hMem4]
    exact hOutput3.normal_words j hj
  · intro x hx
    change x < arena ∨ r4.indices 17 ≤ x at hx
    rw [hFinal.2.2.1] at hx
    exact (congrFun hMem4 x).trans ((hOutput3.memory_frame x hx).trans (congrFun hMem1 x))
  · intro i hi hOut
    have hPart : i∉NLARootCirclePreparationData.indexScratch := by
      intro h;exact hOut (List.mem_append_left _ h)
    exact (assignment_frame finishAssignments (Or.inr rfl) {r3 with pc:=0} i hi hOut).trans
      ((hOutput3.index_frame i hi hPart).trans
      (assignment_frame setupAssignments (Or.inl rfl) {initial with pc:=0} i hi hOut))
  · intro i hi
    exact (congrFun hReals4 i).trans ((hOutput3.real_frame i hi).trans
      ((centre_frame {r1 with pc:=0} i hi).trans (congrFun hReals1 i)))

end NLARootChildNormalization
end
