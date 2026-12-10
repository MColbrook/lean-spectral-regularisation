module

public import SpectralRegularisation.Implementation.ThinTileGathersWork

@[expose] public section

noncomputable section
namespace NLAThinTileProduct
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement NLARectangularTileGeometry NLAThinTileInputs NLAThinTileGathers

theorem readCell_low_frame (before after : ℕ → ℝ) (a rows columns stop : ℕ)
    (hEnd : a+2*rows*columns ≤ stop) (hLow : ∀ x, x < stop → after x = before x)
    (r : Fin rows) (c : Fin columns) : readCell after a columns r c = readCell before a columns r c := by
  have h0 := address_word_bounds a rows columns r c 0 r.isLt c.isLt (by decide)
  have h1 := address_word_bounds a rows columns r c 1 r.isLt c.isLt (by decide)
  apply Complex.ext
  · exact hLow _ (by simpa using h0.2.trans_le hEnd)
  · exact hLow _ (h1.2.trans_le hEnd)

theorem readLeft_low_frame (before after : ℕ → ℝ) (a n w stop : ℕ)
    (hEnd : a+2*n*w ≤ stop) (hLow : ∀ x, x < stop → after x = before x) :
    readLeft after a n w = readLeft before a n w := by
  ext r c
  exact readCell_low_frame before after a n w stop hEnd hLow r c

theorem readRight_low_frame (before after : ℕ → ℝ) (b n w stop : ℕ)
    (hEnd : b+2*w*n ≤ stop) (hLow : ∀ x, x < stop → after x = before x) :
    readRight after b n w = readRight before b n w := by
  ext r c
  exact readCell_low_frame before after b w n stop hEnd hLow r c

/-- Every tile is gathered from the actual ordinary rectangular arrays and
the product uses the actual fixed uniform square backend. Padding, arguments,
all field/index/memory/control steps and matrix workspace are charged. -/
theorem tile_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w a b A B C row column : ℕ) (s : MachineState)
    (h : Inputs n w a b A B C row column s)
    (hLeftEnd : a+2*n*w ≤ A) (hRightEnd : b+2*w*n ≤ A)
    (hAB : A+2*w*w ≤ B) (hBC : B+2*w*w ≤ C) :
    ∃ ticks final, ChainExecution (tileSources scheme) s ticks final ∧ ticks ≤ tileClock q R w ∧
      readMatrix final.memory C w = NLAThinProductBlocking.tileProduct
        (readLeft s.memory a n w) (readRight s.memory b n w) row column ∧
      (∀ x, x < A ∨ NLAUniformMatrixRoot.workspaceEnd q R w A B C ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → i ≤ 1614 → final.indices i = s.indices i) ∧ final.indices 1617 = 0 ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨origins,hOrigins,hInput0,hRow,hColumn,hZero,hmOrigins,hrOrigins,hiOriginLow,hiOrigins⟩ :=
    origins_trace n w a b A B C row column s h
  obtain ⟨tLeft,left,hLeft,htLeft,hLeftValue,hmLeft,hiLeft,hrLeft⟩ :=
    left_trace n w a b A B C row column origins hInput0 hZero hRow hLeftEnd
  rw [hmOrigins] at hLeftValue
  have hInput1 := hInput0.transfer (by intro i hi hi';exact hiLeft i hi)
  have hZero1 : left.indices 1617 = 0 := (hiLeft 1617 (by decide)).trans hZero
  have hColumn1 : left.indices 1616 = column*w := (hiLeft 1616 (by decide)).trans hColumn
  have hRightOriginal := readRight_low_frame origins.memory left.memory b n w A hRightEnd
    (by intro x hx;exact hmLeft x (Or.inl hx))
  rw [hmOrigins] at hRightOriginal
  obtain ⟨tRight,right,hRight,htRight,hRightValue,hmRight,hiRight,hrRight⟩ :=
    right_trace n w a b A B C row column left hInput1 hZero1 hColumn1 (by omega)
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
  · simpa only [tileSources,List.cons_append,List.nil_append] using hAll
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
    (hLeftEnd : a+2*n*w ≤ A) (hRightEnd : b+2*w*n ≤ A)
    (hAB : A+2*w*w ≤ B) (hBC : B+2*w*w ≤ C) :
    ∃ ticks final, execute (tilePairProgram scheme) ticks s = some final ∧ Halted (tilePairProgram scheme) final ∧
      final.pc = programSize (tileSources scheme) ∧ ticks ≤ tileClock q R w ∧
      readMatrix final.memory C w = NLAThinProductBlocking.tileProduct
        (readLeft s.memory a n w) (readRight s.memory b n w) row column ∧
      (∀ x, x < A ∨ NLAUniformMatrixRoot.workspaceEnd q R w A B C ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → i ≤ 1614 → final.indices i = s.indices i) ∧ final.indices 1617 = 0 ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hValue,hm,hiLow,hZero,hi,hr⟩ := tile_trace scheme hq n w a b A B C row column s h hLeftEnd hRightEnd hAB hBC
  have hNonempty : tileSources scheme ≠ [] := by simp [tileSources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (tileSources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (tileSources scheme)}
  refine ⟨ticks,final,he,?_,rfl,ht,hValue,hm,hiLow,hZero,hi,hr⟩
  change (tilePairProgram scheme)[programSize (tileSources scheme)]? = some .halt
  rw [tilePairProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem tilePairProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (n w a b A B C row column : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (h : Inputs n w a b A B C row column s)
    (hLeftEnd : a+2*n*w ≤ A) (hRightEnd : b+2*w*n ≤ A)
    (hAB : A+2*w*w ≤ B) (hBC : B+2*w*w ≤ C) :
    ∃ ticks final, execute (embedProgram before (tilePairProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (tilePairProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize (tileSources scheme) ∧ ticks ≤ tileClock q R w ∧
      readMatrix final.memory C w = NLAThinProductBlocking.tileProduct
        (readLeft s.memory a n w) (readRight s.memory b n w) row column ∧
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
  have heCaller := embedProgram_execute before (tilePairProgram scheme) after stop ticks source result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before (tilePairProgram scheme) after stop result hh,
    congrArg (before.length+·) hp,ht,hValue,hm,hiLow,hZero,hi,hr⟩

/-- This bounds the numerical clock of all tile-pair calls; it does not by
itself assert the execution/charging of a grid controller or scatter/crop. -/
theorem tile_schedule_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ n w, 0 < w → w ≤ n →
      ((NLAThinProductBlocking.blockCount n w*NLAThinProductBlocking.blockCount n w*tileClock q R w:ℕ):ℝ) ≤
        C*(n:ℝ)^2*(w:ℝ)^(ω-2) := by
  obtain ⟨ω,hTwo,hω,C,hC,hMatrix⟩ := NLAFastGramInverseRuntime.exists_matrix_clock_exponent q R p hq hRank hGap
  refine ⟨ω,hTwo,hω,4*(C+100),by positivity,?_⟩
  intro n w hw hwn
  have hW : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hPowerOne := Real.one_le_rpow hW (by linarith : 0 ≤ ω)
  have hSquare : (w:ℝ)^2 ≤ (w:ℝ)^ω := by
    simpa only [Real.rpow_two,pow_two] using Real.rpow_le_rpow_of_exponent_le hW (by linarith : (2:ℝ) ≤ ω)
  have hMatrixW : (NLAUniformMatrixRoot.rootClock q R w:ℝ) ≤ C*(w:ℝ)^ω := by
    simpa only [Nat.max_eq_right hw] using hMatrix w
  have hTile : (tileClock q R w:ℝ) ≤ (C+100)*(w:ℝ)^ω := by
    change ((NLAUniformMatrixRoot.rootClock q R w+56*w*w+44:ℕ):ℝ) ≤ _
    push_cast
    nlinarith only [hMatrixW,hSquare,hPowerOne]
  have hPower := NLAThinProductBlocking.tile_power_bound n w ω hw hwn
  have hCountNonneg : (0:ℝ) ≤ (NLAThinProductBlocking.blockCount n w:ℝ)^2 := sq_nonneg _
  calc
    ((NLAThinProductBlocking.blockCount n w*NLAThinProductBlocking.blockCount n w*tileClock q R w:ℕ):ℝ) =
        (NLAThinProductBlocking.blockCount n w:ℝ)^2*(tileClock q R w:ℝ) := by push_cast;ring
    _ ≤ (NLAThinProductBlocking.blockCount n w:ℝ)^2*((C+100)*(w:ℝ)^ω) :=
      mul_le_mul_of_nonneg_left hTile hCountNonneg
    _ = (C+100)*((NLAThinProductBlocking.blockCount n w:ℝ)^2*(w:ℝ)^ω) := by ring
    _ ≤ (C+100)*(4*(n:ℝ)^2*(w:ℝ)^(ω-2)) := mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = (4*(C+100))*(n:ℝ)^2*(w:ℝ)^(ω-2) := by ring

end NLAThinTileProduct
