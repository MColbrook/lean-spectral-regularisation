module

public import SpectralRegularisation.Implementation.RootDiagonalMatrixMemoryWork

@[expose] public section

/-! Whole ordinary execution and caller of the fixed diagonal writer.
All zero-fill and copy-loop runs are derived from the input words. There
is no initialized output, supplied ghost vector/matrix, future trace or cost input.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootDiagonalMatrix
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLABalancedRecoveryStageSequence NLARealRegisterFrames

structure Output (n source destination : ℕ) (initial final : MachineState) : Prop where
  order : final.indices 0=n
  sourceArg : final.indices 15=source
  destinationArg : final.indices 16=destination
  frontier : final.indices 17=destination+2*n*n
  matrix : (fun i j : Fin n => readComplex final.memory destination (i.val*n+j.val))=
    Matrix.diagonal (fun i : Fin n => readComplex initial.memory source i.val)
  sourceMemory : ∀ address,source≤address → address<source+2*n → final.memory address=initial.memory address
  outside : ∀ address,address<destination ∨ destination+2*n*n≤address → final.memory address=initial.memory address
  indices : ∀ i,46100≤ i → final.indices i=initial.indices i
  reals : ∀ i,2≤ i → final.registers i=initial.registers i

theorem Output.pc_transfer {n source destination : ℕ} {initial final : MachineState}
    (h : Output n source destination initial final) (pc : ℕ) :
    Output n source destination initial {final with pc:=pc} :=
  ⟨h.order,h.sourceArg,h.destinationArg,h.frontier,h.matrix,h.sourceMemory,h.outside,h.indices,h.reals⟩

theorem writeReady_inv (n source destination : ℕ) (original : ℕ→ℝ) (s : MachineState)
    (hN : s.indices 46000=n) (hS : s.indices 46001=source) (hD : s.indices 46002=destination)
    (hW : s.indices 46010=2*n*n)
    (hZero : ∀ i,i<2*n*n → s.memory (destination+i)=0)
    (hOutside : ∀ a,a<destination ∨ destination+2*n*n≤a → s.memory a=original a) :
    WriteInv n source destination original 0 (writeReady s) := by
  refine {
    nCache := by simp [writeReady,hN]
    sourceCache := by simp [writeReady,hS]
    destinationCache := by simp [writeReady,hD]
    wordCount := by simp [writeReady,hW]
    one := by simp [writeReady]
    two := by simp [writeReady]
    nArg := by simp [writeReady,hN]
    sourceArg := by simp [writeReady,hS]
    destinationArg := by simp [writeReady,hD]
    sourcePointer := by simp [writeReady,hS]
    diagonalPointer := by simp [writeReady,hD]
    stride := by simp [writeReady,hN]
    values := ?_
    outside := hOutside }
  intro i hi j hj
  have hb:=matrix_index_bound hi hj
  have hr:=hZero (2*(i*n+j)) (by nlinarith only [hb])
  have him:=hZero (2*(i*n+j)+1) (by nlinarith only [hb])
  apply Complex.ext <;> simp [writeReady,readComplex,hr,him,Nat.add_assoc]

theorem writeFinish_inv {n source destination done : ℕ} {original : ℕ→ℝ} {s : MachineState}
    (h : WriteInv n source destination original done s) :
    WriteInv n source destination original done (writeFinish s) :=
  ⟨by simpa [writeFinish] using h.nCache,by simpa [writeFinish] using h.sourceCache,
    by simpa [writeFinish] using h.destinationCache,by simpa [writeFinish] using h.wordCount,
    by simpa [writeFinish] using h.one,by simpa [writeFinish] using h.two,
    by simpa [writeFinish] using h.nArg,by simpa [writeFinish] using h.sourceArg,
    by simpa [writeFinish] using h.destinationArg,by simpa [writeFinish] using h.sourcePointer,
    by simpa [writeFinish] using h.diagonalPointer,by simpa [writeFinish] using h.stride,
    h.values,h.outside⟩

theorem writeProgram_correct (n source destination : ℕ) (original : ℕ→ℝ) (s : MachineState)
    (hp : s.pc=0) (hN : s.indices 46000=n) (hS : s.indices 46001=source)
    (hD : s.indices 46002=destination) (hW : s.indices 46010=2*n*n)
    (hZero : ∀ i,i<2*n*n → s.memory (destination+i)=0)
    (hOutside : ∀ a,a<destination ∨ destination+2*n*n≤a → s.memory a=original a)
    (hSeparate : source+2*n≤destination ∨ destination+2*n*n≤source) :
    ∃ ticks final,execute writeProgram ticks s=some final ∧ Halted writeProgram final ∧
      ticks≤10*n+13 ∧ WriteInv n source destination original n final ∧
      final.indices 17=destination+2*n*n := by
  let Inv:=WriteInv n source destination original
  have hBody : ∀ j v,j<n → v.pc=11 → v.indices 46006=j → v.indices 46000=n →
      v.indices 46004=1 → Inv j v → ∃ q u,
      execute writeProgram q {v with pc:=12}=some u ∧ q≤8 ∧ u.pc=20 ∧
      u.indices 46006=j ∧ u.indices 46000=n ∧ u.indices 46004=1 ∧
      Inv (j+1) (countedLoopBump u 46006 46004 11) := by
    intro j v hj _hvpc hvj hvn hvone hv
    refine ⟨8,writeBody {v with pc:=12},writeBody_execute _ rfl hv.one hv.two,
      by omega,rfl,?_,?_,?_,?_⟩
    · simpa [writeBody] using hvj
    · simpa [writeBody] using hvn
    · simpa [writeBody] using hvone
    · exact (hv.pc_transfer 12).next hj hSeparate
  let v:=writeReady s
  have hv : Inv 0 v := writeReady_inv n source destination original s hN hS hD hW hZero hOutside
  obtain ⟨q,u,hRun,hExit,_,_,_,hFinal,hCost⟩ :=
    countedLoop_execution writeProgram 46006 46000 46004 11 12 20 21 n 8
      (by decide) (by decide) writeProgram_guard writeProgram_increment Inv hBody n 0 v
      (by omega) rfl (by simp [v,writeReady]) hv.nCache hv.one hv
  have hPrefix:=NLAScalarTrialSelector.execute_trans writeProgram 11 q s v u (writeReady_execute s hp) hRun
  have hTotal:=NLAScalarTrialSelector.execute_trans writeProgram (11+q) 1 s u (writeFinish u)
    hPrefix (writeFinish_execute u hExit)
  have hFinalU : WriteInv n source destination original n u := hFinal.pc_transfer u.pc
  refine ⟨11+q+1,writeFinish u,hTotal,writeFinish_halted u,by omega,writeFinish_inv hFinalU,?_⟩
  simp [writeFinish,hFinalU.destinationCache,hFinalU.wordCount]

theorem diagonalProgram_length : diagonalProgram.length=41 := by decide

theorem diagonalProgram_index_writes : programIndexWritesBelow diagonalProgram 46100 := by
  unfold programIndexWritesBelow; decide

theorem diagonalProgram_real_writes : programRealWritesBelow diagonalProgram 2 := by
  unfold programRealWritesBelow registerDestination; decide

theorem diagonalProgram_correct (n source destination : ℕ) (s : MachineState)
    (hp : s.pc=0) (hN : s.indices 0=n) (hS : s.indices 15=source) (hD : s.indices 16=destination)
    (hSeparate : source+2*n≤destination ∨ destination+2*n*n≤source) :
    ∃ ticks final,execute diagonalProgram ticks s=some final ∧ Halted diagonalProgram final ∧
      ticks≤1000*(n+1)^2 ∧ Output n source destination s final := by
  let p:=NLANaturalIndexCode.run cacheAssignments s
  have hCache : p.indices 46000=n ∧ p.indices 46001=source ∧ p.indices 46002=destination ∧
      p.indices 46010=2*n*n ∧ p.indices 0=2*n*n ∧ p.indices 16=destination := by
    simp [p,cacheAssignments,NLANaturalIndexCode.run,NLANaturalIndexCode.applyAssignment,
      NLANaturalIndexCode.destination,NLANaturalIndexCode.value,hN,hS,hD,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  obtain ⟨hSetup,hSetupHalt,_⟩:=NLANaturalIndexCode.program_correct cacheAssignments s hp
  rw [cacheAssignments_length] at hSetup
  obtain ⟨tz,z,hzRun,hzHalt,_hzpc,hzZero,hzOut,_hzCount,hzNat,_hzReal,hzCost⟩ :=
    NLAZeroWordArray.zeroProgram_correct (2*n*n) destination {p with pc:=0} rfl hCache.2.2.2.2.1 hCache.2.2.2.2.2
  have hOutside : ∀ a,a<destination ∨ destination+2*n*n≤a → z.memory a=s.memory a := by
    intro a ha
    exact (hzOut a ha).trans (congrFun (NLANaturalIndexCode.run_memory cacheAssignments s) a)
  obtain ⟨tw,f,hwRun,hwHalt,hwCost,hInv,hFront⟩ :=
    writeProgram_correct n source destination s.memory {z with pc:=0} rfl
      ((hzNat 46000 (by omega)).trans hCache.1)
      ((hzNat 46001 (by omega)).trans hCache.2.1)
      ((hzNat 46002 (by omega)).trans hCache.2.2.1)
      ((hzNat 46010 (by omega)).trans hCache.2.2.2.1) hzZero hOutside hSeparate
  have hInner:=execute_sequence NLAZeroWordArray.zeroProgram writeProgram {p with pc:=0} z f tz tw hzRun hzHalt hwRun
  have hInnerHalt:=halted_sequence NLAZeroWordArray.zeroProgram writeProgram f hwHalt
  let final:=relocateState (NLANaturalIndexCode.program cacheAssignments).length
    (relocateState NLAZeroWordArray.zeroProgram.length f)
  have hTotal : execute diagonalProgram (8+1+(tz+1+tw)) s=some final :=
    execute_sequence (NLANaturalIndexCode.program cacheAssignments)
      (sequenceProgram NLAZeroWordArray.zeroProgram writeProgram) s p _ 8 (tz+1+tw) hSetup hSetupHalt hInner
  have hNat:=execute_keeps_large_indices diagonalProgram 46100 _ s final diagonalProgram_index_writes hTotal
  have hReal:=execute_keeps_large_reals diagonalProgram 2 _ s final diagonalProgram_real_writes hTotal
  refine ⟨8+1+(tz+1+tw),final,hTotal,?_,?_,?_⟩
  · exact halted_sequence (NLANaturalIndexCode.program cacheAssignments)
      (sequenceProgram NLAZeroWordArray.zeroProgram writeProgram) _ hInnerHalt
  · calc
      _ ≤ 8*n*n+10*n+28 := by nlinarith only [hzCost,hwCost]
      _ ≤ 1000*(n+1)^2 := by nlinarith only [Nat.zero_le (n*n)]
  · refine {
      order := hInv.nArg
      sourceArg := hInv.sourceArg
      destinationArg := hInv.destinationArg
      frontier := hFront
      matrix := ?_
      sourceMemory := ?_
      outside := hInv.outside
      indices := hNat
      reals := hReal }
    · funext i j
      change readComplex f.memory destination (i.val*n+j.val)=_
      rw [hInv.values i.val i.isLt j.val j.isLt]
      by_cases hij : i=j
      · subst j; simp [Matrix.diagonal,i.isLt]
      · have hval : i.val≠j.val := by intro he; exact hij (Fin.ext he)
        simp [Matrix.diagonal,hij,hval]
    · intro address hlo hhi
      apply hInv.outside
      rcases hSeparate with hs|hs <;> omega

theorem diagonalProgram_in_caller (before after : Program) (stop : Instruction)
    (n source destination : ℕ) (s : MachineState)
    (hp : s.pc=before.length) (hN : s.indices 0=n) (hS : s.indices 15=source) (hD : s.indices 16=destination)
    (hSeparate : source+2*n≤destination ∨ destination+2*n*n≤source) :
    ∃ ticks final,execute (embedProgram before diagonalProgram after stop) ticks s=some final ∧
      (embedProgram before diagonalProgram after stop)[final.pc]?=some stop ∧
      ticks≤1000*(n+1)^2 ∧ Output n source destination s final := by
  let start:={s with pc:=0}
  obtain ⟨ticks,f,hRun,hHalt,hCost,hOut⟩ := diagonalProgram_correct n source destination start rfl hN hS hD hSeparate
  have hOrigin : Output n source destination s f :=
    ⟨hOut.order,hOut.sourceArg,hOut.destinationArg,hOut.frontier,hOut.matrix,hOut.sourceMemory,hOut.outside,hOut.indices,hOut.reals⟩
  refine ⟨ticks,relocateState before.length f,?_,embedProgram_halt_target before diagonalProgram after stop f hHalt,
    hCost,hOrigin.pc_transfer _⟩
  have he:=embedProgram_execute before diagonalProgram after stop ticks start f hRun
  have hState : relocateState before.length start=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  rw [hState] at he
  exact he

end NLARootDiagonalMatrix
end
