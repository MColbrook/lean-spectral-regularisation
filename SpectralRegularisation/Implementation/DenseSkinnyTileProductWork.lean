module

public import SpectralRegularisation.Implementation.DenseSkinnyTileGathersWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyTileProduct
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement NLARectangularTileGeometry NLAThinTileInputs NLAThinTileGathers
open NLADenseSkinnyTileInputs NLADenseSkinnyTileGathers

/-- Every tile is gathered from the actual ordinary rectangular arrays and
the product uses the actual fixed uniform square backend. Padding, arguments,
all field/index/memory/control steps and matrix workspace are charged. -/
theorem tile_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b A B C row column : ℕ) (s : MachineState)
    (h : Inputs n w a b A B C row column s)
    (hLeftEnd : a+2*n*n ≤ A) (hRightEnd : b+2*n*w ≤ A)
    (hAB : A+2*w*w ≤ B) (hBC : B+2*w*w ≤ C) :
    ∃ ticks final, ChainExecution (NLADenseSkinnyTileInputs.tileSources scheme) s ticks final ∧ ticks ≤ tileClock q R w ∧
      readMatrix final.memory C w = NLADenseSkinnyTileInputs.contribution
        (readDense s.memory a n) (readSkinny s.memory b n w) row column ∧
      (∀ x, x < A ∨ NLAUniformMatrixRoot.workspaceEnd q R w A B C ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → i ≤ 1614 → final.indices i = s.indices i) ∧ final.indices 1617 = 0 ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨origins,hOrigins,hInput0,hRow,hColumn,hZero,hmOrigins,hrOrigins,hiOriginLow,hiOrigins⟩ :=
    origins_trace n w a b A B C row column s h
  obtain ⟨tLeft,left,hLeft,htLeft,hLeftValue,hmLeft,hiLeft,hrLeft⟩ :=
    NLADenseSkinnyTileGathers.left_trace n w a b A B C row column origins hInput0 hZero hRow hColumn hLeftEnd
  rw [hmOrigins] at hLeftValue
  have hInput1 := hInput0.transfer (by intro i hi hi';exact hiLeft i hi)
  have hZero1 : left.indices 1617 = 0 := (hiLeft 1617 (by decide)).trans hZero
  have hColumn1 : left.indices 1616 = column*w := (hiLeft 1616 (by decide)).trans hColumn
  have hRightOriginal := readSkinny_low_frame origins.memory left.memory b n w A hRightEnd
    (by intro x hx;exact hmLeft x (Or.inl hx))
  rw [hmOrigins] at hRightOriginal
  obtain ⟨tRight,right,hRight,htRight,hRightValue,hmRight,hiRight,hrRight⟩ :=
    NLADenseSkinnyTileGathers.right_trace n w a b A B C row column left hInput1 hZero1 hColumn1 (by omega)
  rw [hRightOriginal] at hRightValue
  have hInput2 := hInput1.transfer (by intro i hi hi';exact hiRight i hi)
  have hZero2 : right.indices 1617 = 0 := (hiRight 1617 (by decide)).trans hZero1
  have hLeftProtected := NLAMatrixPaddingMemory.readMatrix_low_frame left.memory right.memory A w B hAB
    (by intro x hx;exact hmRight x (Or.inl hx))
  rw [hLeftValue] at hLeftProtected
  let args := run multiplyArguments {right with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct multiplyArguments {right with pc := 0} rfl
  have hArgs : args.indices 1004 = w ∧ args.indices 1005 = A ∧ args.indices 1006 = B ∧ args.indices 1007 = C := by
    simp [args,multiplyArguments,run,applyAssignment,value,destination,hInput2.width,
      hInput2.leftTile,hInput2.rightTile,hInput2.outputTile,hZero2]
  have hmArgs : args.memory = right.memory := run_memory _ _
  have hrArgs : args.registers = right.registers := run_reals _ _
  have hiArgs (i : ℕ) (hi : 1600 ≤ i) : args.indices i = right.indices i := by
    apply run_index_outside
    simp [multiplyArguments,destination]
    omega
  obtain ⟨tMul,final,heMul,hhMul,hpMul,htMul,hProduct,hmMul,hiMul,hrMul⟩ :=
    NLAUniformMatrixRoot.rootProgram_correct scheme hq w A B C {args with pc := 0} rfl
      hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2
  rw [hmArgs,hLeftProtected,hRightValue] at hProduct
  have hTail := ChainExecution.cons (NLAUniformMatrixRoot.rootProgram scheme) [] args final final tMul 0 heMul hhMul (ChainExecution.nil final)
  have hMultiply := ChainExecution.cons (program multiplyArguments) _ right args final 4 _ heArgs hhArgs hTail
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append hOrigins hLeft) hRight) hMultiply
  refine ⟨((4+tLeft)+tRight)+(4+1+(tMul+1+0)),final,?_,?_,hProduct,?_,?_,?_,?_,?_⟩
  · simpa only [NLADenseSkinnyTileInputs.tileSources,List.cons_append,List.nil_append] using hAll
  · change _ ≤ NLAUniformMatrixRoot.rootClock q R w+56*w*w+44
    change tMul ≤ NLAUniformMatrixRoot.rootClock q R w at htMul
    nlinarith only [htLeft,htRight,htMul]
  · intro x hx
    have hCover := NLAMatrixRootSetup.rawEnd_covers w A B C
    have hEnd : C+2*w*w ≤ NLAUniformMatrixRoot.workspaceEnd q R w A B C := by
      unfold NLAUniformMatrixRoot.workspaceEnd
      omega
    have hC : x < C ∨ C+2*w*w ≤ x := by omega
    have hWork : x < NLAMatrixRootSetup.rawEnd w A B C ∨ NLAUniformMatrixRoot.workspaceEnd q R w A B C ≤ x := by omega
    have hB : x < B ∨ B+2*w*w ≤ x := by omega
    have hA : x < A ∨ A+2*w*w ≤ x := by omega
    exact (hmMul x hC hWork).trans ((congrFun hmArgs x).trans ((hmRight x hB).trans
      ((hmLeft x hA).trans (congrFun hmOrigins x))))
  · intro i hi hi'
    exact (hiMul i (by omega)).trans ((hiArgs i hi).trans ((hiRight i hi).trans
      ((hiLeft i hi).trans (hiOriginLow i hi hi'))))
  · exact (hiMul 1617 (by decide)).trans ((hiArgs 1617 (by decide)).trans hZero2)
  · intro i hi
    exact (hiMul i (by omega)).trans ((hiArgs i (by omega)).trans ((hiRight i (by omega)).trans
      ((hiLeft i (by omega)).trans (hiOrigins i hi))))
  · intro i hi
    exact (hrMul i hi).trans ((congrFun hrArgs i).trans ((hrRight i (by omega)).trans
      ((hrLeft i (by omega)).trans (congrFun hrOrigins i))))

theorem tilePairProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b A B C row column : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (h : Inputs n w a b A B C row column s)
    (hLeftEnd : a+2*n*n ≤ A) (hRightEnd : b+2*n*w ≤ A)
    (hAB : A+2*w*w ≤ B) (hBC : B+2*w*w ≤ C) :
    ∃ ticks final, execute (NLADenseSkinnyTileInputs.tilePairProgram scheme) ticks s = some final ∧ Halted (NLADenseSkinnyTileInputs.tilePairProgram scheme) final ∧
      final.pc = programSize (NLADenseSkinnyTileInputs.tileSources scheme) ∧ ticks ≤ tileClock q R w ∧
      readMatrix final.memory C w = NLADenseSkinnyTileInputs.contribution
        (readDense s.memory a n) (readSkinny s.memory b n w) row column ∧
      (∀ x, x < A ∨ NLAUniformMatrixRoot.workspaceEnd q R w A B C ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → i ≤ 1614 → final.indices i = s.indices i) ∧ final.indices 1617 = 0 ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hValue,hm,hiLow,hZero,hi,hr⟩ := tile_trace scheme hq n w a b A B C row column s h hLeftEnd hRightEnd hAB hBC
  have hNonempty : NLADenseSkinnyTileInputs.tileSources scheme ≠ [] := by simp [NLADenseSkinnyTileInputs.tileSources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (NLADenseSkinnyTileInputs.tileSources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (NLADenseSkinnyTileInputs.tileSources scheme)}
  refine ⟨ticks,final,he,?_,rfl,ht,hValue,hm,hiLow,hZero,hi,hr⟩
  change (NLADenseSkinnyTileInputs.tilePairProgram scheme)[programSize (NLADenseSkinnyTileInputs.tileSources scheme)]? = some .halt
  rw [NLADenseSkinnyTileInputs.tilePairProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem tilePairProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (n w a b A B C row column : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (h : Inputs n w a b A B C row column s)
    (hLeftEnd : a+2*n*n ≤ A) (hRightEnd : b+2*n*w ≤ A)
    (hAB : A+2*w*w ≤ B) (hBC : B+2*w*w ≤ C) :
    ∃ ticks final, execute (embedProgram before (NLADenseSkinnyTileInputs.tilePairProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (NLADenseSkinnyTileInputs.tilePairProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize (NLADenseSkinnyTileInputs.tileSources scheme) ∧ ticks ≤ tileClock q R w ∧
      readMatrix final.memory C w = NLADenseSkinnyTileInputs.contribution
        (readDense s.memory a n) (readSkinny s.memory b n w) row column ∧
      (∀ x, x < A ∨ NLAUniformMatrixRoot.workspaceEnd q R w A B C ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → i ≤ 1614 → final.indices i = s.indices i) ∧ final.indices 1617 = 0 ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  have hSource : Inputs n w a b A B C row column source :=
    ⟨h.rows,h.width,h.left,h.right,h.leftTile,h.rightTile,h.outputTile,h.row,h.column⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hValue,hm,hiLow,hZero,hi,hr⟩ :=
    tilePairProgram_correct scheme hq n w a b A B C row column source rfl hSource hLeftEnd hRightEnd hAB hBC
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before (NLADenseSkinnyTileInputs.tilePairProgram scheme) after stop ticks source result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (NLADenseSkinnyTileInputs.tilePairProgram scheme) after stop result hh,
    congrArg (before.length+·) hp,ht,hValue,hm,hiLow,hZero,hi,hr⟩


end NLADenseSkinnyTileProduct

