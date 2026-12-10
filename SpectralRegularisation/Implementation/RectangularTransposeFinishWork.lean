module

public import SpectralRegularisation.Implementation.RectangularConjugateTransposeWork

@[expose] public section

noncomputable section
namespace NLARectangularTransposeFinish
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement NLARectangularTileGeometry NLARectangularCropRoot
open NLARectangularConjugateTranspose
open scoped ComplexConjugate

theorem transpose_trace (rows cols source output : ℕ) (s : MachineState)
    (h : Caches rows cols source output s) :
    ∃ ticks final, ChainExecution [program transposeArguments,NLAMatrixConjugateTranspose.transposeProgram] s ticks final ∧
      ticks ≤ 13*(side rows cols)*(side rows cols)+7*(side rows cols)+12 ∧
      readMatrix final.memory (transposeBase rows cols source output) (side rows cols) =
        (readMatrix s.memory (freshBase rows cols source output) (side rows cols))ᴴ ∧
      Caches rows cols source output final ∧
      (∀ x, x < transposeBase rows cols source output ∨ workspaceEnd rows cols source output ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1530 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 3 ≤ i → final.registers i = s.registers i) := by
  let args := run transposeArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct transposeArguments {s with pc := 0} rfl
  have hArgs : args.indices 0 = side rows cols ∧ args.indices 16 = freshBase rows cols source output ∧
      args.indices 17 = transposeBase rows cols source output := by
    simp [args,transposeArguments,run,applyAssignment,value,destination,h.side_eq,h.fresh_eq,h.transpose_eq,h.zero]
  have hArgIndex (i : ℕ) (hi : 1500 ≤ i) : args.indices i = s.indices i := by
    apply run_index_outside
    simp [transposeArguments,destination]
    omega
  have hmArgs : args.memory = s.memory := run_memory _ _
  have hrArgs : args.registers = s.registers := run_reals _ _
  have hCaches := Caches.transfer rows cols source output h (by intro i hlo hhi;exact hArgIndex i hlo)
  obtain ⟨final,he,hh,hp,hValue,hm,hi,hr⟩ :=
    NLAMatrixConjugateTranspose.transposeProgram_correct (side rows cols)
      (freshBase rows cols source output) (transposeBase rows cols source output) {args with pc := 0}
      rfl hArgs.1 hArgs.2.1 hArgs.2.2 (Or.inl (by simp [transposeBase,Nat.mul_assoc]))
  rw [hmArgs] at hValue
  have tailTrace := ChainExecution.cons NLAMatrixConjugateTranspose.transposeProgram [] args final final
    (13*(side rows cols)*(side rows cols)+7*(side rows cols)+7) 0 he hh (ChainExecution.nil final)
  refine ⟨3+1+((13*(side rows cols)*(side rows cols)+7*(side rows cols)+7)+1+0),final,
    ChainExecution.cons (program transposeArguments) _ s args final 3 _ heArgs hhArgs tailTrace,
    by omega,hValue,Caches.transfer rows cols source output hCaches (by intro i hlo hhi;exact hi i (by omega) (by omega)),?_,?_,?_⟩
  · intro x hx
    exact (hm x (by simpa only [workspaceEnd,Nat.mul_assoc] using hx)).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega) (by omega)).trans (hArgIndex i (by omega))
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

theorem crop_trace (rows cols source output : ℕ) (s : MachineState)
    (h : Caches rows cols source output s) :
    ∃ ticks final, ChainExecution [program cropArguments,NLARectangularCropRows.cropProgram] s ticks final ∧
      ticks ≤ cols*(12*rows+13)+16 ∧
      readRect final.memory output cols rows =
        (fun i j => readCell s.memory (transposeBase rows cols source output) (side rows cols) i.val j.val) ∧
      Caches rows cols source output final ∧
      (∀ x, x < output ∨ output+2*rows*cols ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1530 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let args := run cropArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct cropArguments {s with pc := 0} rfl
  have hArgs : args.indices 1400 = cols ∧ args.indices 1401 = rows ∧
      args.indices 1402 = side rows cols ∧ args.indices 1403 = transposeBase rows cols source output ∧
      args.indices 1404 = output := by
    simp [args,cropArguments,run,applyAssignment,value,destination,h.rows_eq,h.cols_eq,h.side_eq,h.transpose_eq,h.output_eq,h.zero]
  have hArgIndex (i : ℕ) (hi : 1500 ≤ i) : args.indices i = s.indices i := by
    apply run_index_outside
    simp [cropArguments,destination]
    omega
  have hmArgs : args.memory = s.memory := run_memory _ _
  have hrArgs : args.registers = s.registers := run_reals _ _
  have hCaches := Caches.transfer rows cols source output h (by intro i hlo hhi;exact hArgIndex i hlo)
  have hEnd : output+2*cols*rows ≤ transposeBase rows cols source output := by
    have hx := (fresh_covers rows cols source output).2
    unfold transposeBase
    nlinarith
  obtain ⟨t,final,he,hh,hp,ht,hWords,hm,hInputs,hi,hr⟩ :=
    NLARectangularCropRoot.cropProgram_correct cols (side rows cols) rows
      (transposeBase rows cols source output) output {args with pc := 0}
      rfl hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2.1 hArgs.2.2.2.2
      (by unfold side;omega) (Or.inr hEnd)
  have hValues := cropProgram_rectangular_values cols (side rows cols) rows
    (transposeBase rows cols source output) output args.memory final.memory hWords
  rw [hmArgs] at hValues
  have tailTrace := ChainExecution.cons NLARectangularCropRows.cropProgram [] args final final t 0 he hh (ChainExecution.nil final)
  refine ⟨5+1+(t+1+0),final,
    ChainExecution.cons (program cropArguments) _ s args final 5 _ heArgs hhArgs tailTrace,
    by omega,?_,Caches.transfer rows cols source output hCaches (by intro i hlo hhi;exact hi i (by omega)),?_,?_,?_⟩
  · rw [hValues]
    funext i j
    simp [readCell,NLARectangularTileGeometry.address,Nat.mul_comm]
  · intro x hx
    exact (hm x (by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hx)).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgIndex i (by omega))
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

theorem transpose_trace_complete (rows cols source output : ℕ) (s : MachineState)
    (h : Inputs rows cols source output s) :
    ∃ ticks final, ChainExecution sources s ticks final ∧
      ticks ≤ 80*(rows+cols+1)^2 ∧
      readRect final.memory output cols rows = (readRect s.memory source rows cols)ᴴ ∧
      Inputs rows cols source output final ∧
      (∀ x, (x < output ∨ output+2*rows*cols ≤ x) →
        (x < freshBase rows cols source output ∨ workspaceEnd rows cols source output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1530 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨tg,gathered,hg,htg,hgValue,hgCaches,hgm,hgi,hgr⟩ := gather_trace rows cols source output s h
  obtain ⟨tt,transposed,htt,httBound,htValue,htCaches,htm,hti,htr⟩ := transpose_trace rows cols source output gathered hgCaches
  obtain ⟨tc,final,hc,htc,hcValue,hcCaches,hcm,hci,hcr⟩ := crop_trace rows cols source output transposed htCaches
  have hAll := NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append hg htt) hc
  refine ⟨(tg+tt)+tc,final,?_,?_,?_,hcCaches.toInputs,?_,?_,?_⟩
  · simpa only [sources,List.cons_append,List.nil_append] using hAll
  · have hm : rows ≤ side rows cols := by unfold side;omega
    have hn : cols ≤ side rows cols := by unfold side;omega
    have hmn := Nat.mul_le_mul hm hn
    dsimp only [side] at htg httBound hm hn hmn
    nlinarith only [htg,httBound,htc,hmn,Nat.zero_le rows,Nat.zero_le cols]
  · rw [hcValue]
    funext i j
    let iN : Fin (side rows cols) := ⟨i.val,by unfold side;omega⟩
    let jN : Fin (side rows cols) := ⟨j.val,by unfold side;omega⟩
    have hx := congrFun (congrFun htValue iN) jN
    rw [hgValue] at hx
    have hc0 : readCell transposed.memory (transposeBase rows cols source output) (side rows cols) i.val j.val =
        readMatrix transposed.memory (transposeBase rows cols source output) (side rows cols) iN jN :=
      (readMatrix_cell _ _ _ iN jN).symm
    rw [hc0,hx]
    change star (if j.val < rows ∧ i.val < cols then readCell s.memory source cols j.val i.val else 0) =
      star ((readRect s.memory source rows cols) j i)
    rw [if_pos ⟨j.isLt,i.isLt⟩]
    congr 1
    simp [readRect,readCell,NLARectangularTileGeometry.address,Nat.mul_comm]
  · intro x ho hw
    have hgOutside : x < freshBase rows cols source output ∨ freshBase rows cols source output+2*(side rows cols)*(side rows cols) ≤ x := by
      unfold workspaceEnd transposeBase at hw
      omega
    have htOutside : x < transposeBase rows cols source output ∨ workspaceEnd rows cols source output ≤ x := by
      unfold transposeBase
      omega
    exact (hcm x ho).trans ((htm x htOutside).trans (hgm x hgOutside))
  · intro i hi;exact (hci i hi).trans ((hti i hi).trans (hgi i hi))
  · intro i hi;exact (hcr i hi).trans ((htr i (by omega)).trans (hgr i (by omega)))

end NLARectangularTransposeFinish
