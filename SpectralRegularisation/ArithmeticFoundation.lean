/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license; see LICENSE.
AI-assisted development by OpenAI Codex. See formalization.yaml.
-/
module

public import SpectralRegularisation.ResolventFoundation

@[expose] public section

/-! Actual fixed120-entry coefficient-input circle sampler, evaluator and argmax composition. -/

noncomputable section

namespace NLAOrdinaryPhaseMachine

set_option maxRecDepth 4096

open DeterministicSpectralRegularisation

def mesh (D : ℕ) : ℕ := 100 * (D + 1)
def sampleCount (D : ℕ) : ℕ := 4 * (mesh D + 1)
def pointBase (D cb : ℕ) : ℕ := cb + 2 * (D + 1)
def valueBase (D cb : ℕ) : ℕ := pointBase D cb + 2 * sampleCount D

def phasePrefix : Program := [
  .indexLiteral 1 100 1,
  .indexMul 0 16 1 2,
  .indexLiteral 2 1 3,
  .indexAdd 12 0 2 4,
  .indexLiteral 3 4 5,
  .indexMul 12 12 3 6,
  .indexLiteral 3 2 7,
  .indexMul 9 16 3 8,
  .indexAdd 9 15 9 9,
  .indexMul 10 12 3 10,
  .indexAdd 10 9 10 11,
  .indexLiteral 6 0 12,
  .indexAdd 5 9 6 13]

def gridStop : Instruction := .indexLiteral 6 0 52
def evaluationStop : Instruction := .indexLiteral 6 0 92
def argmaxStop : Instruction := .indexLiteral 6 2 113

def gridToEvaluation : Program := [
  .indexAdd 0 12 6 53,
  .indexAdd 5 9 6 54,
  .indexAdd 6 10 6 55]

def evaluationToArgmax : Program := [
  .indexAdd 0 12 6 93,
  .indexAdd 5 10 6 94]

def selectionSuffix : Program := [
  .indexMul 6 4 6 114,
  .indexAdd 6 9 6 115,
  .read 8 6 116,
  .indexLiteral 2 1 117,
  .indexAdd 6 6 2 118,
  .read 9 6 119,
  .halt]

def mappedGrid : Program := NLACayleyGridMachine.gridProgram.map (relocateInstruction 13 gridStop)
def mappedEvaluation : Program := NLAComplexPointEvaluation.pointEvaluationProgram.map
  (relocateInstruction 55 evaluationStop)
def mappedArgmax : Program := NLAComplexArgmax.argmaxProgram.map (relocateInstruction 94 argmaxStop)

def evaluationPrefix : Program := phasePrefix ++ mappedGrid ++ gridToEvaluation
def argmaxPrefix : Program := evaluationPrefix ++ mappedEvaluation ++ evaluationToArgmax
def phaseProgram : Program := argmaxPrefix ++ mappedArgmax ++ selectionSuffix

def evaluationSuffix : Program := evaluationToArgmax ++ mappedArgmax ++ selectionSuffix
def gridContinuation : Program := gridToEvaluation ++ mappedEvaluation ++ evaluationSuffix

theorem phaseProgram_length : phaseProgram.length = 120 := by decide
theorem phasePrefix_length : phasePrefix.length = 13 := by decide
theorem evaluationPrefix_length : evaluationPrefix.length = 55 := by decide
theorem argmaxPrefix_length : argmaxPrefix.length = 94 := by decide

theorem phase_as_grid : phaseProgram = embedProgram phasePrefix
    NLACayleyGridMachine.gridProgram gridContinuation gridStop := by decide

theorem phase_as_evaluation : phaseProgram = embedProgram evaluationPrefix
    NLAComplexPointEvaluation.pointEvaluationProgram evaluationSuffix evaluationStop := by decide

theorem phase_as_argmax : phaseProgram = embedProgram argmaxPrefix
    NLAComplexArgmax.argmaxProgram selectionSuffix argmaxStop := by decide

def setupFirst (s : MachineState) (D : ℕ) : MachineState :=
  let ix := Function.update s.indices 1 100
  let ix := Function.update ix 0 (mesh D)
  let ix := Function.update ix 2 1
  let ix := Function.update ix 12 (mesh D + 1)
  let ix := Function.update ix 3 4
  {s with pc := 6, indices := Function.update ix 12 (sampleCount D)}

def setupResult (s : MachineState) (D cb : ℕ) : MachineState :=
  let u := setupFirst s D
  let ix := Function.update u.indices 3 2
  let ix := Function.update ix 9 (pointBase D cb)
  let ix := Function.update ix 10 (valueBase D cb)
  let ix := Function.update ix 6 0
  {u with pc := 13, indices := Function.update ix 5 (pointBase D cb)}

theorem setup_first_execute (s : MachineState) (D : ℕ)
    (hpc : s.pc = 0) (hK : s.indices 16 = D + 1) :
    execute phaseProgram 6 s = some (setupFirst s D) := by
  simp [execute, step, phaseProgram, argmaxPrefix, evaluationPrefix, phasePrefix,
    hpc, hK, setupFirst, mesh, sampleCount, Nat.mul_comm]

theorem setup_second_execute (s : MachineState) (D cb : ℕ)
    (hBase : s.indices 15 = cb) (hK : s.indices 16 = D + 1) :
    execute phaseProgram 7 (setupFirst s D) = some (setupResult s D cb) := by
  simp [execute, step, phaseProgram, argmaxPrefix, evaluationPrefix, phasePrefix,
    hBase, hK, setupFirst, setupResult, pointBase, valueBase, Nat.mul_comm, Function.update_idem]

theorem setup_execute (s : MachineState) (D cb : ℕ)
    (hpc : s.pc = 0) (hBase : s.indices 15 = cb) (hK : s.indices 16 = D + 1) :
    execute phaseProgram 13 s = some (setupResult s D cb) :=
  NLACayleySampleMachine.execute_trans _ 6 7 s _ _
    (setup_first_execute s D hpc hK) (setup_second_execute s D cb hBase hK)

theorem setupResult_fields (s : MachineState) (D cb : ℕ)
    (hBase : s.indices 15 = cb) (hK : s.indices 16 = D + 1) :
    (setupResult s D cb).indices 0 = mesh D ∧
      (setupResult s D cb).indices 5 = pointBase D cb ∧
      (setupResult s D cb).indices 6 = 0 ∧
      (setupResult s D cb).indices 9 = pointBase D cb ∧
      (setupResult s D cb).indices 10 = valueBase D cb ∧
      (setupResult s D cb).indices 12 = sampleCount D ∧
      (setupResult s D cb).indices 15 = cb ∧
      (setupResult s D cb).indices 16 = D + 1 ∧
      (setupResult s D cb).memory = s.memory ∧
      (setupResult s D cb).registers = s.registers := by
  simp [setupResult, setupFirst, hBase, hK]

structure Metadata (D cb : ℕ) (s : MachineState) : Prop where
  points : s.indices 9 = pointBase D cb
  values : s.indices 10 = valueBase D cb
  count : s.indices 12 = sampleCount D
  coefficients : s.indices 15 = cb
  degree : s.indices 16 = D + 1

theorem Metadata.transfer {D cb : ℕ} {s u : MachineState} (hs : Metadata D cb s)
    (hi : ∀ r, 9 ≤ r → u.indices r = s.indices r) : Metadata D cb u :=
  ⟨(hi 9 (by decide)).trans hs.points, (hi 10 (by decide)).trans hs.values,
    (hi 12 (by decide)).trans hs.count, (hi 15 (by decide)).trans hs.coefficients,
    (hi 16 (by decide)).trans hs.degree⟩

theorem setup_metadata (s : MachineState) (D cb : ℕ)
    (hBase : s.indices 15 = cb) (hK : s.indices 16 = D + 1) :
    Metadata D cb (setupResult s D cb) := by
  constructor <;> simp [setupResult, setupFirst, hBase, hK]

theorem pc_of_fetch (p : Program) (N target : ℕ) (hLength : p.length = N)
    (instruction : Instruction)
    (hUnique : ∀ i : Fin N, p[i.val]? = some instruction → i.val = target)
    (s : MachineState) (hFetch : p[s.pc]? = some instruction) : s.pc = target := by
  have hBound : s.pc < N := by
    rw [← hLength]
    exact (List.getElem?_eq_some_iff.mp hFetch).1
  exact hUnique ⟨s.pc, hBound⟩ hFetch

theorem phase_grid_stop_unique :
    ∀ i : Fin 120, phaseProgram[i.val]? = some gridStop → i.val = 51 := by decide

theorem phase_argmax_stop_unique :
    ∀ i : Fin 120, phaseProgram[i.val]? = some argmaxStop → i.val = 112 := by decide

theorem grid_stage (s : MachineState) (D cb : ℕ) (h : ℝ)
    (hpc : s.pc = 13) (hN : s.indices 0 = mesh D)
    (hB : s.indices 5 = pointBase D cb) (hRadius : s.registers 10 = h)
    (hMeta : Metadata D cb s) :
    ∃ t u, execute phaseProgram t s = some u ∧ t ≤ 88 * (mesh D + 1) + 39 ∧
      u.pc = 51 ∧ Metadata D cb u ∧
      u.memory = NLACayleyGridMachine.writeSamples s.memory (pointBase D cb)
        (NLACayleyGridMachine.flatSample (mesh D) h) (sampleCount D) ∧
      (∀ r, 15 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, he, ht, hStop, h0, h5, h3, hm, hi, hr⟩ :=
    NLACayleyGridMachine.grid_in_caller phasePrefix gridContinuation gridStop s
      (mesh D) (pointBase D cb) h (by simp [mesh])
      (by simpa only [phasePrefix_length] using hpc) hN hB hRadius
  rw [← phase_as_grid] at he hStop
  exact ⟨t, u, he, ht, pc_of_fetch phaseProgram 120 51 phaseProgram_length gridStop
    phase_grid_stop_unique u hStop, hMeta.transfer hi, hm, hr⟩

def evaluationInput (s : MachineState) (D cb : ℕ) : MachineState :=
  let ix := Function.update s.indices 6 0
  let ix := Function.update ix 0 (sampleCount D)
  let ix := Function.update ix 5 (pointBase D cb)
  {s with pc := 55, indices := Function.update ix 6 (valueBase D cb)}

theorem grid_bridge (s : MachineState) (D cb : ℕ) (hpc : s.pc = 51)
    (hm : Metadata D cb s) :
    execute phaseProgram 4 s = some (evaluationInput s D cb) := by
  simp [execute, step, phaseProgram, argmaxPrefix, evaluationPrefix, phasePrefix, mappedGrid,
    mappedEvaluation, mappedArgmax, NLACayleyGridMachine.gridProgram,
    NLACayleyGridMachine.gridPrefix, NLACayleyGridMachine.gridSuffix, embedProgram,
    NLACayleySampleMachine.sampleProgram, gridToEvaluation, relocateInstruction, gridStop,
    hpc, hm.points, hm.values, hm.count, evaluationInput]

theorem evaluationInput_metadata (s : MachineState) (D cb : ℕ) (hm : Metadata D cb s) :
    Metadata D cb (evaluationInput s D cb) :=
  hm.transfer (by intro r hr; simp [evaluationInput, Function.update_of_ne (by omega : r ≠ 6),
    Function.update_of_ne (by omega : r ≠ 0), Function.update_of_ne (by omega : r ≠ 5)])

theorem output_disjoint (D cb : ℕ) :
    Disjoint (Set.Ico (valueBase D cb) (valueBase D cb + 2 * sampleCount D))
      (Set.Ico cb (cb + 2 * (D + 1))) ∧
    Disjoint (Set.Ico (valueBase D cb) (valueBase D cb + 2 * sampleCount D))
      (Set.Ico (pointBase D cb) (pointBase D cb + 2 * sampleCount D)) := by
  constructor <;> apply Set.disjoint_left.mpr <;> intro a ha hb <;>
    simp only [Set.mem_Ico, valueBase, pointBase] at ha hb <;> omega

def argmaxInput (s : MachineState) (D cb : ℕ) : MachineState :=
  let ix := Function.update s.indices 6 0
  let ix := Function.update ix 0 (sampleCount D)
  {s with pc := 94, indices := Function.update ix 5 (valueBase D cb)}

theorem evaluation_bridge (s : MachineState) (D cb : ℕ) (hpc : s.pc = 91)
    (hm : Metadata D cb s) :
    execute phaseProgram 3 s = some (argmaxInput s D cb) := by
  have h91 : phaseProgram[91]? = some (.indexLiteral 6 0 92) := by decide
  have h92 : phaseProgram[92]? = some (.indexAdd 0 12 6 93) := by decide
  have h93 : phaseProgram[93]? = some (.indexAdd 5 10 6 94) := by decide
  simp [execute, step, h91, h92, h93, hpc, hm.values, hm.count, argmaxInput]

theorem argmaxInput_metadata (s : MachineState) (D cb : ℕ) (hm : Metadata D cb s) :
    Metadata D cb (argmaxInput s D cb) :=
  hm.transfer (by intro r hr; simp [argmaxInput, Function.update_of_ne (by omega : r ≠ 6),
    Function.update_of_ne (by omega : r ≠ 0), Function.update_of_ne (by omega : r ≠ 5)])

def selectedState (s : MachineState) (D cb j : ℕ) : MachineState :=
  let a := pointBase D cb + 2 * j
  let ix := Function.update s.indices 6 a
  let ix := Function.update ix 2 1
  let ix := Function.update ix 6 (a + 1)
  let re := Function.update s.registers 8 (s.memory a)
  {s with pc := 119, indices := ix, registers := Function.update re 9 (s.memory (a + 1))}

theorem selected_execute (s : MachineState) (D cb j : ℕ) (hpc : s.pc = 112)
    (hJ : s.indices 4 = j) (hm : Metadata D cb s) :
    execute phaseProgram 7 s = some (selectedState s D cb j) := by
  rw [phase_as_argmax]
  simp [execute, step, embedProgram, argmaxPrefix_length, NLAComplexArgmax.argmaxProgram,
    selectionSuffix, relocateInstruction, argmaxStop, hpc, hJ, hm.points, selectedState,
    Nat.mul_comm, Function.update_idem]

theorem phaseProgram_index_writes : programIndexWritesBelow phaseProgram 13 := by
  unfold programIndexWritesBelow
  decide

theorem flat_sample_member (D : ℕ) (h : ℝ) (i : ℕ) (hi : i < sampleCount D) :
    ∃ k : Fin 4, ∃ j : Fin (NLACirclePhaseSampling.phaseMesh D + 1),
      NLACayleyGridMachine.flatSample (mesh D) h i =
        NLACirclePhaseSampling.circleSample h (NLACirclePhaseSampling.phaseMesh D) k j := by
  have hq : 0 < mesh D + 1 := by omega
  have hk : i / (mesh D + 1) < 4 := by
    apply (Nat.div_lt_iff_lt_mul hq).2
    simpa only [sampleCount, Nat.mul_comm] using hi
  refine ⟨⟨i / (mesh D + 1), hk⟩, ⟨i % (mesh D + 1), Nat.mod_lt _ hq⟩, ?_⟩
  simp only [NLACayleyGridMachine.flatSample, NLACayleyGridMachine.sampleAt,
    NLACirclePhaseSampling.circleSample, NLACayleyCircleGrid.quarterTurn,
    NLACirclePhaseSampling.phaseMesh, mesh, mul_assoc]

theorem circle_sample_flat (D : ℕ) (h : ℝ) (k : Fin 4)
    (j : Fin (NLACirclePhaseSampling.phaseMesh D + 1)) :
    NLACirclePhaseSampling.circleSample h (NLACirclePhaseSampling.phaseMesh D) k j =
      NLACayleyGridMachine.flatSample (mesh D) h (k.val * (mesh D + 1) + j.val) := by
  have hj : j.val < mesh D + 1 := j.isLt
  rw [NLACayleyGridMachine.flatSample_eq (mesh D) h k.val j.val hj]
  simp only [NLACirclePhaseSampling.circleSample, NLACayleyGridMachine.sampleAt,
    NLACayleyCircleGrid.quarterTurn, NLACirclePhaseSampling.phaseMesh, mesh, mul_assoc]

theorem selected_grid_contract (p : Polynomial ℂ) (D : ℕ) (hDegree : p.natDegree ≤ D)
    (h : ℝ) (hh : 0 < h) (i : ℕ) (hi : i < sampleCount D)
    (hMax : ∀ k < sampleCount D,
      ‖p.eval (NLACayleyGridMachine.flatSample (mesh D) h k)‖ ≤
        ‖p.eval (NLACayleyGridMachine.flatSample (mesh D) h i)‖) :
    ‖NLACayleyGridMachine.flatSample (mesh D) h i‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖p.eval z‖) '' Metric.sphere 0 h) ≤
        ‖p.eval (NLACayleyGridMachine.flatSample (mesh D) h i)‖ := by
  apply NLACirclePhaseSelection.selected_sample_contract p D hDegree h hh
    (NLACayleyGridMachine.flatSample (mesh D) h i) (flat_sample_member D h i hi)
  intro k j
  rw [circle_sample_flat]
  apply hMax
  have hj : j.val ≤ mesh D := by
    have hj' : j.val < mesh D + 1 := j.isLt
    omega
  have hk := k.isLt
  dsimp only [sampleCount]
  nlinarith

theorem evaluation_stage (s : MachineState) (p : Polynomial ℂ) (D cb : ℕ) (h : ℝ)
    (hDegree : p.natDegree ≤ D) (hpc : s.pc = 55) (hm : Metadata D cb s)
    (hN : s.indices 0 = sampleCount D) (hP : s.indices 5 = pointBase D cb)
    (hV : s.indices 6 = valueBase D cb)
    (hCoeffs : ∀ k ≤ D, s.memory (cb + 2 * k) = (p.coeff k).re ∧
      s.memory (cb + 2 * k + 1) = (p.coeff k).im)
    (hPoints : ∀ i < sampleCount D,
      s.memory (pointBase D cb + 2 * i) = (NLACayleyGridMachine.flatSample (mesh D) h i).re ∧
      s.memory (pointBase D cb + 2 * i + 1) = (NLACayleyGridMachine.flatSample (mesh D) h i).im) :
    ∃ u, execute phaseProgram (sampleCount D * (14 * (D + 1) + 18) + 6) s = some u ∧
      u.pc = 91 ∧ Metadata D cb u ∧
      (∀ i < sampleCount D,
        u.memory (valueBase D cb + 2 * i) = (p.eval (NLACayleyGridMachine.flatSample (mesh D) h i)).re ∧
        u.memory (valueBase D cb + 2 * i + 1) = (p.eval (NLACayleyGridMachine.flatSample (mesh D) h i)).im) ∧
      (∀ a, a < valueBase D cb ∨ valueBase D cb + 2 * sampleCount D ≤ a →
        u.memory a = s.memory a) ∧
      (∀ a ∈ Set.Ico (pointBase D cb) (pointBase D cb + 2 * sampleCount D),
        u.memory a = s.memory a) ∧
      (∀ r, 15 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨u, he, hStop, hpcu, hVals, hOut, hPs, hCs, h0, h5, h6, h8, hi, hr⟩ :=
    NLAComplexPointEvaluation.pointEvaluationProgram_eval_in_caller evaluationPrefix
      evaluationSuffix evaluationStop (sampleCount D) D (pointBase D cb) (valueBase D cb) cb
      p (NLACayleyGridMachine.flatSample (mesh D) h) hDegree s
      (by simpa only [evaluationPrefix_length] using hpc) hN hm.degree hP hV hm.coefficients
      hCoeffs hPoints (output_disjoint D cb).1 (output_disjoint D cb).2
  rw [← phase_as_evaluation] at he
  exact ⟨u, he, by simpa only [evaluationPrefix_length] using hpcu,
    hm.transfer hi, hVals, hOut, hPs, fun r hr' => hr r (by omega)⟩

theorem argmax_stage (s : MachineState) (p : Polynomial ℂ) (D cb : ℕ) (h : ℝ)
    (hpc : s.pc = 94) (hm : Metadata D cb s) (hN : s.indices 0 = sampleCount D)
    (hV : s.indices 5 = valueBase D cb)
    (hValues : ∀ i < sampleCount D,
      s.memory (valueBase D cb + 2 * i) = (p.eval (NLACayleyGridMachine.flatSample (mesh D) h i)).re ∧
      s.memory (valueBase D cb + 2 * i + 1) = (p.eval (NLACayleyGridMachine.flatSample (mesh D) h i)).im) :
    ∃ t u j, execute phaseProgram t s = some u ∧ u.pc = 112 ∧
      t ≤ 12 * sampleCount D + 7 ∧ j < sampleCount D ∧ u.indices 4 = j ∧
      (∀ k < sampleCount D,
        ‖p.eval (NLACayleyGridMachine.flatSample (mesh D) h k)‖ ≤
          ‖p.eval (NLACayleyGridMachine.flatSample (mesh D) h j)‖) ∧
      u.memory = s.memory ∧ Metadata D cb u ∧
      (∀ r, 15 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, j, he, hStop, ht, hj, hIndex, hScore, hMax, hFirst, hMem, h0, h5, hi, hr⟩ :=
    NLAComplexArgmax.argmax_in_caller argmaxPrefix selectionSuffix argmaxStop
      (sampleCount D) (valueBase D cb) (by simp [sampleCount])
      (fun i => p.eval (NLACayleyGridMachine.flatSample (mesh D) h i)) s
      (by simpa only [argmaxPrefix_length] using hpc) hN hV hValues
  rw [← phase_as_argmax] at he hStop
  exact ⟨t, u, j, he, pc_of_fetch phaseProgram 120 112 phaseProgram_length argmaxStop
    phase_argmax_stop_unique u hStop, ht, hj, hIndex, hMax, hMem,
    hm.transfer (fun r hr' => hi r (by omega)), fun r hr' => hr r (by omega)⟩

theorem phase_cost_bound (D tg ta : ℕ)
    (hGrid : tg ≤ 88 * (mesh D + 1) + 39) (hArg : ta ≤ 12 * sampleCount D + 7) :
    13 + tg + 4 + (sampleCount D * (14 * (D + 1) + 18) + 6) + 3 + ta + 7 ≤
      27000 * (D + 1) ^ 2 := by
  dsimp only [sampleCount, mesh] at hGrid hArg ⊢
  nlinarith only [hGrid, hArg, Nat.zero_le D]

theorem phase_run (s : MachineState) (p : Polynomial ℂ) (D cb : ℕ) (h : ℝ)
    (hDegree : p.natDegree ≤ D) (hpc : s.pc = 0) (hBase : s.indices 15 = cb)
    (hK : s.indices 16 = D + 1) (hRadius : s.registers 10 = h)
    (hCoeffs : ∀ k ≤ D, s.memory (cb + 2 * k) = (p.coeff k).re ∧
      s.memory (cb + 2 * k + 1) = (p.coeff k).im) :
    ∃ t u j, execute phaseProgram t s = some u ∧ Halted phaseProgram u ∧
      t ≤ 27000 * (D + 1) ^ 2 ∧ j < sampleCount D ∧
      u.registers 8 = (NLACayleyGridMachine.flatSample (mesh D) h j).re ∧
      u.registers 9 = (NLACayleyGridMachine.flatSample (mesh D) h j).im ∧
      (∀ i < sampleCount D,
        ‖p.eval (NLACayleyGridMachine.flatSample (mesh D) h i)‖ ≤
          ‖p.eval (NLACayleyGridMachine.flatSample (mesh D) h j)‖) ∧
      (∀ a, a < pointBase D cb ∨ valueBase D cb + 2 * sampleCount D ≤ a →
        u.memory a = s.memory a) ∧
      (∀ r, 13 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 15 ≤ r → u.registers r = s.registers r) := by
  let a := setupResult s D cb
  have hSetup := setup_execute s D cb hpc hBase hK
  have hFields := setupResult_fields s D cb hBase hK
  have hMeta := setup_metadata s D cb hBase hK
  obtain ⟨tg, g, hGrid, hGridCost, hGpc, hGmeta, hGmem, hGreg⟩ :=
    grid_stage a D cb h rfl hFields.1 hFields.2.1 hRadius hMeta
  have hGmem' : g.memory = NLACayleyGridMachine.writeSamples s.memory (pointBase D cb)
      (NLACayleyGridMachine.flatSample (mesh D) h) (sampleCount D) := by
    simpa only [a, setupResult, setupFirst] using hGmem
  have hGridCoeffs : ∀ k ≤ D, g.memory (cb + 2 * k) = (p.coeff k).re ∧
      g.memory (cb + 2 * k + 1) = (p.coeff k).im := by
    intro k hk
    rw [hGmem']
    have hre := NLACayleyGridMachine.writeSamples_outside s.memory (pointBase D cb)
      (NLACayleyGridMachine.flatSample (mesh D) h) (sampleCount D) (cb + 2 * k)
      (Or.inl (by unfold pointBase; omega))
    have him := NLACayleyGridMachine.writeSamples_outside s.memory (pointBase D cb)
      (NLACayleyGridMachine.flatSample (mesh D) h) (sampleCount D) (cb + 2 * k + 1)
      (Or.inl (by unfold pointBase; omega))
    exact ⟨hre.trans (hCoeffs k hk).1, him.trans (hCoeffs k hk).2⟩
  have hGridPoints : ∀ i < sampleCount D,
      g.memory (pointBase D cb + 2 * i) = (NLACayleyGridMachine.flatSample (mesh D) h i).re ∧
      g.memory (pointBase D cb + 2 * i + 1) = (NLACayleyGridMachine.flatSample (mesh D) h i).im := by
    intro i hi
    rw [hGmem']
    exact NLACayleyGridMachine.writeSamples_values _ _ _ _ _ hi
  let b := evaluationInput g D cb
  have hGB := grid_bridge g D cb hGpc hGmeta
  have hBmeta := evaluationInput_metadata g D cb hGmeta
  obtain ⟨v, hEval, hVpc, hVmeta, hValues, hVout, hVpoints, hVreg⟩ :=
    evaluation_stage b p D cb h hDegree rfl hBmeta (by simp [b, evaluationInput])
      (by simp [b, evaluationInput]) (by simp [b, evaluationInput]) hGridCoeffs hGridPoints
  let c := argmaxInput v D cb
  have hVA := evaluation_bridge v D cb hVpc hVmeta
  have hCmeta := argmaxInput_metadata v D cb hVmeta
  obtain ⟨ta, w, j, hArg, hWpc, hArgCost, hj, hWindex, hMax, hWmem, hWmeta, hWreg⟩ :=
    argmax_stage c p D cb h rfl hCmeta (by simp [c, argmaxInput])
      (by simp [c, argmaxInput]) hValues
  have hSelect := selected_execute w D cb j hWpc hWindex hWmeta
  have h1 := NLACayleySampleMachine.execute_trans _ 13 tg s a g hSetup hGrid
  have h2 := NLACayleySampleMachine.execute_trans _ (13 + tg) 4 s g b h1 hGB
  have h3 := NLACayleySampleMachine.execute_trans _ (13 + tg + 4)
    (sampleCount D * (14 * (D + 1) + 18) + 6) s b v h2 hEval
  have h4 := NLACayleySampleMachine.execute_trans _
    (13 + tg + 4 + (sampleCount D * (14 * (D + 1) + 18) + 6)) 3 s v c h3 hVA
  have h5 := NLACayleySampleMachine.execute_trans _
    (13 + tg + 4 + (sampleCount D * (14 * (D + 1) + 18) + 6) + 3) ta s c w h4 hArg
  have hAll := NLACayleySampleMachine.execute_trans _
    (13 + tg + 4 + (sampleCount D * (14 * (D + 1) + 18) + 6) + 3 + ta) 7 s w
      (selectedState w D cb j) h5 hSelect
  have hSelectedMemory :
      w.memory (pointBase D cb + 2 * j) = (NLACayleyGridMachine.flatSample (mesh D) h j).re ∧
      w.memory (pointBase D cb + 2 * j + 1) = (NLACayleyGridMachine.flatSample (mesh D) h j).im := by
    rw [hWmem]
    constructor
    · exact (hVpoints _ ⟨by omega, by omega⟩).trans (hGridPoints j hj).1
    · exact (hVpoints _ ⟨by omega, by omega⟩).trans (hGridPoints j hj).2
  refine ⟨_, selectedState w D cb j, j, hAll, ?_, ?_, hj, ?_, ?_, hMax, ?_, ?_, ?_⟩
  · have h119 : phaseProgram[119]? = some .halt := by decide
    exact h119
  · exact phase_cost_bound D tg ta hGridCost hArgCost
  · simpa [selectedState] using hSelectedMemory.1
  · simpa [selectedState] using hSelectedMemory.2
  · intro addr hAddr
    change w.memory addr = s.memory addr
    rw [hWmem]
    change v.memory addr = s.memory addr
    have hOut : addr < valueBase D cb ∨ valueBase D cb + 2 * sampleCount D ≤ addr := by
      rcases hAddr with hAddr | hAddr
      · exact Or.inl (by unfold valueBase; omega)
      · exact Or.inr hAddr
    rw [hVout addr hOut]
    change g.memory addr = s.memory addr
    rw [hGmem']
    apply NLACayleyGridMachine.writeSamples_outside
    rcases hAddr with hAddr | hAddr
    · exact Or.inl hAddr
    · exact Or.inr (by unfold valueBase at hAddr; omega)
  · exact execute_keeps_large_indices phaseProgram 13 _ s _ phaseProgram_index_writes hAll
  · intro r hr
    have hR := (hWreg r hr).trans ((hVreg r hr).trans (hGreg r hr))
    simpa [selectedState, c, argmaxInput, b, evaluationInput, a, setupResult, setupFirst,
      Function.update_of_ne (by omega : r ≠ 8), Function.update_of_ne (by omega : r ≠ 9)] using hR

def outputValue (s : MachineState) : ℂ := ⟨s.registers 8, s.registers 9⟩

theorem phase_halt_unique :
    ∀ i : Fin 120, phaseProgram[i.val]? = some .halt → i.val = 119 := by decide

/-- One fixed program computes a genuine rational-grid sample and a 0.98
near-maximum of the actual polynomial on the actual positive-radius circle.
No sample, value, maximum, derivative bound or selection witness is supplied. -/
theorem phaseProgram_correct (s : MachineState) (p : Polynomial ℂ) (D cb : ℕ) (h : ℝ)
    (hDegree : p.natDegree ≤ D) (hh : 0 < h) (hpc : s.pc = 0)
    (hBase : s.indices 15 = cb) (hK : s.indices 16 = D + 1) (hRadius : s.registers 10 = h)
    (hCoeffs : ∀ k ≤ D, s.memory (cb + 2 * k) = (p.coeff k).re ∧
      s.memory (cb + 2 * k + 1) = (p.coeff k).im) :
    ∃ t u, execute phaseProgram t s = some u ∧ Halted phaseProgram u ∧
      u.pc = 119 ∧ t ≤ 27000 * (D + 1) ^ 2 ∧ ‖outputValue u‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖p.eval z‖) '' Metric.sphere 0 h) ≤
        ‖p.eval (outputValue u)‖ ∧
      (∀ a, a < pointBase D cb ∨ valueBase D cb + 2 * sampleCount D ≤ a →
        u.memory a = s.memory a) ∧
      (∀ r, 13 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 15 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, j, he, hHalt, ht, hj, hRe, hIm, hMax, hm, hi, hr⟩ :=
    phase_run s p D cb h hDegree hpc hBase hK hRadius hCoeffs
  have hOut : outputValue u = NLACayleyGridMachine.flatSample (mesh D) h j :=
    Complex.ext hRe hIm
  have hc := selected_grid_contract p D hDegree h hh j hj hMax
  refine ⟨t, u, he, hHalt, pc_of_fetch phaseProgram 120 119 phaseProgram_length .halt
    phase_halt_unique u hHalt, ht, ?_, ?_, hm, hi, hr⟩
  · simpa only [hOut] using hc.1
  · simpa only [hOut] using hc.2

/-- The complete computed phase is composable in an arbitrary static caller;
the caller replacement is fetched but not executed or charged here. -/
theorem phaseProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (p : Polynomial ℂ) (D cb : ℕ) (h : ℝ)
    (hDegree : p.natDegree ≤ D) (hh : 0 < h) (hpc : s.pc = before.length)
    (hBase : s.indices 15 = cb) (hK : s.indices 16 = D + 1) (hRadius : s.registers 10 = h)
    (hCoeffs : ∀ k ≤ D, s.memory (cb + 2 * k) = (p.coeff k).re ∧
      s.memory (cb + 2 * k + 1) = (p.coeff k).im) :
    ∃ t u, execute (embedProgram before phaseProgram after stop) t s = some u ∧
      (embedProgram before phaseProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 119 ∧ t ≤ 27000 * (D + 1) ^ 2 ∧ ‖outputValue u‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖p.eval z‖) '' Metric.sphere 0 h) ≤
        ‖p.eval (outputValue u)‖ ∧
      (∀ a, a < pointBase D cb ∨ valueBase D cb + 2 * sampleCount D ≤ a →
        u.memory a = s.memory a) ∧
      (∀ r, 13 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 15 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, he, hh', hpcu, ht, hNorm, hNear, hm, hi, hr⟩ :=
    phaseProgram_correct {s with pc := 0} p D cb h hDegree hh rfl hBase hK hRadius hCoeffs
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before phaseProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  exact ⟨t, relocateState before.length u, hRun,
    embedProgram_halt_target before phaseProgram after stop u hh',
    congrArg (before.length + ·) hpcu, ht, hNorm, hNear, hm, hi, hr⟩

end NLAOrdinaryPhaseMachine

end

/-! Actual real-register destination and frame semantics for composed programs. -/

noncomputable section

namespace NLARealRegisterFrames

open DeterministicSpectralRegularisation

def registerDestination : Instruction → Option ℕ
  | .literal d _ _ => some d
  | .copy d _ _ => some d
  | .add d _ _ _ => some d
  | .sub d _ _ _ => some d
  | .mul d _ _ _ => some d
  | .div d _ _ _ => some d
  | .read d _ _ => some d
  | .indexToReal d _ _ => some d
  | _ => none

def programKeepsReal (p : Program) (r : ℕ) : Prop :=
  p.all (fun instruction => decide (registerDestination instruction ≠ some r)) = true

def programRealWritesBelow (p : Program) (bound : ℕ) : Prop :=
  p.all (fun instruction => match registerDestination instruction with
    | none => true
    | some r => decide (r < bound)) = true

theorem step_keeps_real (p : Program) (r : ℕ) (s u : MachineState)
    (hKeep : programKeepsReal p r) (he : step p s = some u) :
    u.registers r = s.registers r := by
  cases hInst : p[s.pc]? with
  | none => simp [step, hInst] at he
  | some instruction =>
    have hMem : instruction ∈ p := by
      obtain ⟨hBound, hEq⟩ := List.getElem?_eq_some_iff.mp hInst
      rw [← hEq]
      exact List.getElem_mem hBound
    have hDest : registerDestination instruction ≠ some r :=
      of_decide_eq_true ((List.all_eq_true.mp hKeep) instruction hMem)
    unfold step at he
    rw [hInst] at he
    cases instruction <;> simp only [registerDestination] at hDest
    all_goals simp_all [ne_comm]
    all_goals try obtain ⟨_, he⟩ := he
    all_goals try rw [← he]
    all_goals simp_all [Function.update]

theorem execute_keeps_real (p : Program) (r t : ℕ) (s u : MachineState)
    (hKeep : programKeepsReal p r) (he : execute p t s = some u) :
    u.registers r = s.registers r := by
  induction t generalizing s with
  | zero =>
    have hSU : s = u := Option.some.inj he
    rw [← hSU]
  | succ t ih =>
    cases hs : step p s with
    | none => simp [execute, hs] at he
    | some v =>
      have hv : execute p t v = some u := by simpa only [execute, hs, Option.bind_some] using he
      exact (ih v hv).trans (step_keeps_real p r s v hKeep hs)

theorem writes_below_keeps (p : Program) (bound r : ℕ)
    (hWrites : programRealWritesBelow p bound) (hr : bound ≤ r) : programKeepsReal p r := by
  apply List.all_eq_true.mpr
  intro instruction hMem
  have hB := (List.all_eq_true.mp hWrites) instruction hMem
  simp only [decide_eq_true_eq]
  intro heq
  have hLow : r < bound := of_decide_eq_true (by simpa only [heq] using hB)
  omega

theorem execute_keeps_large_reals (p : Program) (bound t : ℕ) (s u : MachineState)
    (hWrites : programRealWritesBelow p bound) (he : execute p t s = some u) :
    ∀ r, bound ≤ r → u.registers r = s.registers r :=
  fun r hr => execute_keeps_real p r t s u (writes_below_keeps p bound r hWrites hr) he

end NLARealRegisterFrames

end

/-! Actual fixed49-entry general-denominator finite node-safe trial selector. -/

noncomputable section

namespace NLAGeneralTrialSelector

open DeterministicSpectralRegularisation NLAScalarTrialSelector NLAScalarNodeAvoidance

/-- The supplied positive denominator is real register 14. The row table is
the existing four-word table at zero and its row count is index 1. -/
def entryPrefix : Program := [
  .indexLiteral 2 1 1,
  .indexLiteral 3 0 2,
  .indexLiteral 4 0 3,
  .indexLiteral 5 0 4,
  .copy 0 14 5,
  .indexLiteral 6 0 15]

def generalSelectorProgram : Program := embedProgram entryPrefix selectorProgram [] .halt

theorem prefix_length : entryPrefix.length = 6 := by decide
theorem generalSelectorProgram_length : generalSelectorProgram.length = 49 := by decide

theorem generalSelectorProgram_index_writes : programIndexWritesBelow generalSelectorProgram 7 := by
  unfold programIndexWritesBelow
  decide

theorem generalSelectorProgram_real_writes :
    NLARealRegisterFrames.programRealWritesBelow generalSelectorProgram 14 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

def prefixResult (s : MachineState) (D : ℝ) : MachineState :=
  let ix := Function.update s.indices 2 1
  let ix := Function.update ix 3 0
  let ix := Function.update ix 4 0
  let ix := Function.update ix 5 0
  {s with
    pc := 15
    indices := Function.update ix 6 0
    registers := Function.update s.registers 0 D}

theorem prefix_execute (s : MachineState) (D : ℝ) (hpc : s.pc = 0)
    (hD : s.registers 14 = D) :
    execute generalSelectorProgram 6 s = some (prefixResult s D) := by
  simp [execute, step, generalSelectorProgram, embedProgram, entryPrefix, hpc, hD, prefixResult]

theorem general_initialise (D : ℝ) (hD : 0 < D) (m : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hWord : s.registers 14 = D) (hM : s.indices 1 = m) :
    ∃ u, execute generalSelectorProgram 16 s = some (relocateState 6 u) ∧
      Ready D m 0 0 u ∧ u.memory = s.memory := by
  let v : MachineState := {prefixResult s D with pc := 9}
  let w := setupConstantState v
  let u := trialStartState D 0 w
  have hV0 : v.registers 0 = D := by simp [v, prefixResult]
  have hW1 : w.registers 1 = 1 := by simp [w, setupConstantState]
  have hWInv : w.registers 2 = 1 / D := by simp [w, setupConstantState, hV0]
  have hWFactor : w.registers 3 = 100 * D ^ 2 := by
    simp only [w, setupConstantState, Function.update_self, hV0]
    ring
  have hWM : w.indices 1 = m := by simp [w, v, setupConstantState, prefixResult, hM]
  have hWOne : w.indices 2 = 1 := by simp [w, v, setupConstantState, prefixResult]
  have hWJ : w.indices 3 = 0 := by simp [w, v, setupConstantState, prefixResult]
  have hOld : execute selectorProgram 10 v = some u := execute_trans _ 5 5 v w u
    (selector_setup_constants v rfl (by rw [hV0]; exact hD.ne'))
    (selector_start_trial D 0 w rfl hWJ hW1 hWInv)
  have hEmbedded := embedProgram_execute entryPrefix selectorProgram [] .halt 10 v u hOld
  have hStart : relocateState entryPrefix.length v = prefixResult s D := by
    simp [relocateState, prefix_length, v, prefixResult]
  rw [hStart] at hEmbedded
  refine ⟨u, execute_trans _ 6 10 s (prefixResult s D) _ (prefix_execute s D hpc hWord)
    (by simpa only [generalSelectorProgram, prefix_length] using hEmbedded),
    trialStart_ready D m 0 w hWM hWOne hWJ hW1 hWInv hWFactor, rfl⟩

/-- Actual executed selection for any admissible supplied denominator. This
includes n=0,m=0 and n=1; the coarse quadratic corollary below uses n≥2. -/
theorem general_selector_correct (n m : ℕ) (hm : m ≤ n) (D : ℝ)
    (hD : 1 ≤ D) (hSpacing : 4 * (n : ℝ) ≤ D)
    (a b : ℕ → ℂ) (ha : ∀ k < m, a k ≠ 0) (s : MachineState)
    (hpc : s.pc = 0) (hWord : s.registers 14 = D) (hM : s.indices 1 = m)
    (hmem : rowMemory m a b s.memory) :
    ∃ t u j, execute generalSelectorProgram t s = some u ∧ Halted generalSelectorProgram u ∧
      u.pc = 46 ∧ t ≤ 16 + (2 * n + 1) * (22 * m + 7) ∧ j ≤ 2 * n ∧
      u.indices 3 = j ∧ u.registers 4 = trialScale D j ∧ u.memory = s.memory ∧
      (∀ k < m, ‖a k‖ / (10 * D) ≤ ‖trialValue D j (a k) (b k)‖) ∧
      (∀ r, 7 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 14 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨J, hJ⟩ := exists_trial_for_finite_nodes n D hD hSpacing
    (by simpa only [Fintype.card_fin] using hm)
    (fun k : Fin m => a k.val) (fun k : Fin m => b k.val) (fun k => ha k.val k.isLt)
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hTarget : ∀ k < m, ¬testLeft D (trialScale D (0 + J.val)) (a k) (b k) < squareNorm (a k) := by
    intro k hk hbad
    simp only [Nat.zero_add] at hbad
    have hFail := (test_fails_iff D hDpos J.val (a k) (b k)).mp hbad
    exact not_lt_of_ge (hJ (⟨k, hk⟩ : Fin m)) hFail
  obtain ⟨v, hInit, hv, hvMem⟩ := general_initialise D hDpos m s hpc hWord hM
  obtain ⟨t, u, j, hRun, ht, hj0, hj, hHalt, hu, huMem, hPass⟩ :=
    seek_passing_candidate D m a b J.val 0 hTarget v hv (by simpa only [hvMem] using hmem)
  have hRunEmbedded := embedProgram_execute entryPrefix selectorProgram [] .halt t v u hRun
  have hAll : execute generalSelectorProgram (16 + t) s = some (relocateState 6 u) :=
    execute_trans _ 16 t s (relocateState 6 v) _ hInit
      (by simpa only [generalSelectorProgram, prefix_length] using hRunEmbedded)
  refine ⟨16 + t, relocateState 6 u, j, hAll, ?_, ?_, ?_, ?_, hu.trial, hu.scale,
    huMem.trans hvMem, ?_, ?_, ?_⟩
  · apply embedProgram_halt_target entryPrefix selectorProgram [] .halt
    simp [Halted, selectorProgram, hHalt]
  · simp [relocateState, hHalt]
  · have hJBound : J.val ≤ 2 * n := Nat.le_of_lt_succ J.isLt
    nlinarith
  · have hJBound : J.val ≤ 2 * n := Nat.le_of_lt_succ J.isLt
    omega
  · intro k hk
    exact le_of_not_gt (fun hFail => hPass k hk ((test_fails_iff D hDpos j (a k) (b k)).mpr hFail))
  · exact execute_keeps_large_indices generalSelectorProgram 7 _ s _ generalSelectorProgram_index_writes hAll
  · exact NLARealRegisterFrames.execute_keeps_large_reals generalSelectorProgram 14 _ s _
      generalSelectorProgram_real_writes hAll

theorem quadratic_cost (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n) :
    16 + (2 * n + 1) * (22 * m + 7) ≤ 100 * n ^ 2 := by
  have hProduct := Nat.mul_le_mul_left (2 * n + 1) (show 22 * m + 7 ≤ 22 * n + 7 by omega)
  have hSq : 2 * n ≤ n ^ 2 := by nlinarith
  nlinarith

theorem general_selector_quadratic (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n) (D : ℝ)
    (hD : 1 ≤ D) (hSpacing : 4 * (n : ℝ) ≤ D)
    (a b : ℕ → ℂ) (ha : ∀ k < m, a k ≠ 0) (s : MachineState)
    (hpc : s.pc = 0) (hWord : s.registers 14 = D) (hM : s.indices 1 = m)
    (hmem : rowMemory m a b s.memory) :
    ∃ t u j, execute generalSelectorProgram t s = some u ∧ Halted generalSelectorProgram u ∧
      u.pc = 46 ∧ t ≤ 100 * n ^ 2 ∧ j ≤ 2 * n ∧
      u.indices 3 = j ∧ u.registers 4 = trialScale D j ∧ u.memory = s.memory ∧
      (∀ k < m, ‖a k‖ / (10 * D) ≤ ‖trialValue D j (a k) (b k)‖) ∧
      (∀ r, 7 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 14 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, j, he, hh, hp, ht, hj, hi, hs, hm', hg, hix, hr⟩ :=
    general_selector_correct n m hm D hD hSpacing a b ha s hpc hWord hM hmem
  exact ⟨t, u, j, he, hh, hp, ht.trans (quadratic_cost n m hn hm), hj, hi, hs, hm', hg, hix, hr⟩

theorem ordinary_selector_correct (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n)
    (a b : ℕ → ℂ) (ha : ∀ k < m, a k ≠ 0) (s : MachineState)
    (hpc : s.pc = 0) (hWord : s.registers 14 = 1000 * (n : ℝ) ^ 4)
    (hM : s.indices 1 = m) (hmem : rowMemory m a b s.memory) :
    ∃ t u j, execute generalSelectorProgram t s = some u ∧ Halted generalSelectorProgram u ∧
      u.pc = 46 ∧ t ≤ 100 * n ^ 2 ∧ j ≤ 2 * n ∧ u.indices 3 = j ∧
      u.registers 4 = 1 + (j : ℝ) / (1000 * (n : ℝ) ^ 4) ∧ u.memory = s.memory ∧
      (∀ k < m, ‖a k‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖a k - b k * (u.registers 4 : ℂ)‖) ∧
      (∀ r, 7 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 14 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, j, he, hh, hp, ht, hj, hi, hs, hm', hg, hix, hr⟩ :=
    general_selector_quadratic n m hn hm (denominator n)
      (denominator_bounds n hn).1 (denominator_bounds n hn).2 a b ha s hpc hWord hM hmem
  refine ⟨t, u, j, he, hh, hp, ht, hj, hi, hs, hm', ?_, hix, hr⟩
  intro k hk
  have hTen : 10 * denominator n = 10000 * (n : ℝ) ^ 4 := by unfold denominator; ring
  simpa only [hTen, trialValue, ← hs] using hg k hk

def weightedDenominator (n J : ℕ) : ℝ := 1000 * (n : ℝ) * (J : ℝ)

theorem weighted_denominator_bounds (n J : ℕ) (hn : 2 ≤ n) (hJ : 1 ≤ J) :
    1 ≤ weightedDenominator n J ∧ 4 * (n : ℝ) ≤ weightedDenominator n J := by
  have hNR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hProd : (n : ℝ) ≤ (n : ℝ) * (J : ℝ) := by nlinarith
  constructor <;> unfold weightedDenominator <;> nlinarith

/-- The weighted instance actually guarantees denominator 10000 n J, which
is stronger than the manuscript's 65536 n J node threshold. -/
theorem weighted_selector_correct (n m J : ℕ) (hn : 2 ≤ n) (hm : m ≤ n) (hJ : 1 ≤ J)
    (a b : ℕ → ℂ) (ha : ∀ k < m, a k ≠ 0) (s : MachineState)
    (hpc : s.pc = 0) (hWord : s.registers 14 = 1000 * (n : ℝ) * (J : ℝ))
    (hM : s.indices 1 = m) (hmem : rowMemory m a b s.memory) :
    ∃ t u j, execute generalSelectorProgram t s = some u ∧ Halted generalSelectorProgram u ∧
      u.pc = 46 ∧ t ≤ 100 * n ^ 2 ∧ j ≤ 2 * n ∧ u.indices 3 = j ∧
      u.registers 4 = 1 + (j : ℝ) / (1000 * (n : ℝ) * (J : ℝ)) ∧ u.memory = s.memory ∧
      (∀ k < m, ‖a k‖ / (10000 * (n : ℝ) * (J : ℝ)) ≤
        ‖a k - b k * (u.registers 4 : ℂ)‖) ∧
      (∀ r, 7 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 14 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, j, he, hh, hp, ht, hj, hi, hs, hm', hg, hix, hr⟩ :=
    general_selector_quadratic n m hn hm (weightedDenominator n J)
      (weighted_denominator_bounds n J hn hJ).1 (weighted_denominator_bounds n J hn hJ).2
      a b ha s hpc hWord hM hmem
  refine ⟨t, u, j, he, hh, hp, ht, hj, hi, hs, hm', ?_, hix, hr⟩
  intro k hk
  have hTen : 10 * weightedDenominator n J = 10000 * (n : ℝ) * (J : ℝ) := by
    unfold weightedDenominator
    ring
  simpa only [hTen, trialValue, ← hs] using hg k hk

theorem general_selector_in_caller (before after : Program) (stop : Instruction)
    (n m : ℕ) (hm : m ≤ n) (D : ℝ) (hD : 1 ≤ D) (hSpacing : 4 * (n : ℝ) ≤ D)
    (a b : ℕ → ℂ) (ha : ∀ k < m, a k ≠ 0) (s : MachineState)
    (hpc : s.pc = before.length) (hWord : s.registers 14 = D) (hM : s.indices 1 = m)
    (hmem : rowMemory m a b s.memory) :
    ∃ t u j, execute (embedProgram before generalSelectorProgram after stop) t s = some u ∧
      (embedProgram before generalSelectorProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 46 ∧ t ≤ 16 + (2 * n + 1) * (22 * m + 7) ∧
      j ≤ 2 * n ∧ u.indices 3 = j ∧ u.registers 4 = trialScale D j ∧ u.memory = s.memory ∧
      (∀ k < m, ‖a k‖ / (10 * D) ≤ ‖trialValue D j (a k) (b k)‖) ∧
      (∀ r, 7 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 14 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, j, he, hh, hp, ht, hj, hi, hs, hm', hg, hix, hr⟩ :=
    general_selector_correct n m hm D hD hSpacing a b ha {s with pc := 0} rfl hWord hM hmem
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before generalSelectorProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  exact ⟨t, relocateState before.length u, j, hRun,
    embedProgram_halt_target before generalSelectorProgram after stop u hh,
    congrArg (before.length + ·) hp, ht, hj, hi, hs, hm', hg, hix, hr⟩

end NLAGeneralTrialSelector

end

/-! Actual fixed28-entry node-row materialization from evaluated complex arrays and phase. -/

noncomputable section

namespace NLAEvaluatedNodeRows

open DeterministicSpectralRegularisation NLAScalarTrialSelector NLARealRegisterFrames

def nodeRowsProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 3 0 3,
  .indexBranchLT 1 0 4 27,
  .read 0 5 5,
  .indexAdd 5 5 2 6,
  .read 1 5 7,
  .indexAdd 5 5 2 8,
  .read 2 6 9,
  .indexAdd 6 6 2 10,
  .read 3 6 11,
  .indexAdd 6 6 2 12,
  .mul 4 24 2 13,
  .mul 5 25 3 14,
  .sub 4 4 5 15,
  .mul 5 24 3 16,
  .mul 6 25 2 17,
  .add 5 5 6 18,
  .write 3 0 19,
  .indexAdd 3 3 2 20,
  .write 3 1 21,
  .indexAdd 3 3 2 22,
  .write 3 4 23,
  .indexAdd 3 3 2 24,
  .write 3 5 25,
  .indexAdd 3 3 2 26,
  .indexAdd 1 1 2 3,
  .halt]

theorem nodeRowsProgram_length : nodeRowsProgram.length = 28 := by decide
theorem nodeRowsProgram_index_writes : programIndexWritesBelow nodeRowsProgram 7 := by
  unfold programIndexWritesBelow
  decide
theorem nodeRowsProgram_real_writes : programRealWritesBelow nodeRowsProgram 7 := by
  unfold programRealWritesBelow
  decide

def loadState (s : MachineState) (a b : ℂ) : MachineState :=
  {s with
    pc := 12
    indices := Function.update (Function.update s.indices 5 (s.indices 5 + 2)) 6 (s.indices 6 + 2)
    registers := Function.update (Function.update (Function.update
      (Function.update s.registers 0 a.re) 1 a.im) 2 b.re) 3 b.im}

def productState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 4 (s.registers 24 * s.registers 2)
  let re := Function.update re 5 (s.registers 25 * s.registers 3)
  let re := Function.update re 4 (s.registers 24 * s.registers 2 - s.registers 25 * s.registers 3)
  let re := Function.update re 5 (s.registers 24 * s.registers 3)
  let re := Function.update re 6 (s.registers 25 * s.registers 2)
  {s with
    pc := 18
    registers := Function.update re 5
      (s.registers 24 * s.registers 3 + s.registers 25 * s.registers 2)}

def storeState (s : MachineState) : MachineState :=
  let a := s.indices 3
  let mem := Function.update s.memory a (s.registers 0)
  let mem := Function.update mem (a + 1) (s.registers 1)
  let mem := Function.update mem (a + 2) (s.registers 4)
  let mem := Function.update mem (a + 3) (s.registers 5)
  {s with pc := 26, memory := mem, indices := Function.update s.indices 3 (a + 4)}

def rowResult (s : MachineState) (a b : ℂ) : MachineState := storeState (productState (loadState s a b))

theorem load_execute (s : MachineState) (a b : ℂ) (hpc : s.pc = 4) (hOne : s.indices 2 = 1)
    (hA : s.memory (s.indices 5) = a.re ∧ s.memory (s.indices 5 + 1) = a.im)
    (hB : s.memory (s.indices 6) = b.re ∧ s.memory (s.indices 6 + 1) = b.im) :
    execute nodeRowsProgram 8 s = some (loadState s a b) := by
  simp [execute, step, nodeRowsProgram, hpc, hOne, hA.1, hA.2, hB.1, hB.2,
    loadState, Nat.add_assoc, Function.update_idem]

theorem product_execute (s : MachineState) (hpc : s.pc = 12) :
    execute nodeRowsProgram 6 s = some (productState s) := by
  simp [execute, step, nodeRowsProgram, hpc, productState]

theorem store_execute (s : MachineState) (hpc : s.pc = 18) (hOne : s.indices 2 = 1) :
    execute nodeRowsProgram 8 s = some (storeState s) := by
  simp [execute, step, nodeRowsProgram, hpc, hOne, storeState,
    Nat.add_assoc, Function.update_idem]

theorem row_execute (s : MachineState) (a b : ℂ) (hpc : s.pc = 4) (hOne : s.indices 2 = 1)
    (hA : s.memory (s.indices 5) = a.re ∧ s.memory (s.indices 5 + 1) = a.im)
    (hB : s.memory (s.indices 6) = b.re ∧ s.memory (s.indices 6 + 1) = b.im) :
    execute nodeRowsProgram 22 s = some (rowResult s a b) :=
  NLAScalarTrialSelector.execute_trans _ 14 8 s _ _
    (NLAScalarTrialSelector.execute_trans _ 8 6 s _ _ (load_execute s a b hpc hOne hA hB)
      (product_execute _ rfl)) (store_execute _ rfl hOne)

def rowWrittenMemory (memory : ℕ → ℝ) (address : ℕ) (a b : ℂ) : ℕ → ℝ :=
  Function.update (Function.update (Function.update (Function.update memory address a.re)
    (address + 1) a.im) (address + 2) b.re) (address + 3) b.im

theorem rowResult_memory (s : MachineState) (a b t₀ : ℂ)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im) :
    (rowResult s a b).memory = rowWrittenMemory s.memory (s.indices 3) a (t₀ * b) := by
  simp [rowResult, storeState, productState, loadState, rowWrittenMemory,
    hRe, hIm, Complex.mul_re, Complex.mul_im]

theorem rowWritten_values (memory : ℕ → ℝ) (address : ℕ) (a b : ℂ) (k : ℕ) (hk : k < 4) :
    rowWrittenMemory memory address a b (address + k) = nodeWords a b k := by
  interval_cases k <;> simp [rowWrittenMemory, nodeWords]

theorem rowWritten_other (memory : ℕ → ℝ) (address : ℕ) (a b : ℂ) (k : ℕ)
    (hk : k < address ∨ address + 4 ≤ k) : rowWrittenMemory memory address a b k = memory k := by
  simp only [rowWrittenMemory]
  repeat rw [Function.update_of_ne (by omega)]

structure RowsInv (m pb qb : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (initial : MachineState)
    (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = m
  one : s.indices 2 = 1
  left : s.indices 5 = pb + 2 * j
  right : s.indices 6 = qb + 2 * j
  output : s.indices 3 = 4 * j
  phaseRe : s.registers 24 = t₀.re
  phaseIm : s.registers 25 = t₀.im
  rows : ∀ i < j, ∀ k < 4, s.memory (4 * i + k) = nodeWords (a i) (t₀ * b i) k
  outside : ∀ addr, 4 * j ≤ addr → s.memory addr = initial.memory addr

theorem rowsInv_pc {m pb qb j : ℕ} {a b : ℕ → ℂ} {t₀ : ℂ} {initial s : MachineState}
    (h : RowsInv m pb qb a b t₀ initial j s) (pc : ℕ) :
    RowsInv m pb qb a b t₀ initial j {s with pc := pc} :=
  ⟨h.count, h.one, h.left, h.right, h.output, h.phaseRe, h.phaseIm, h.rows, h.outside⟩

theorem rowsInv_next {m pb qb j : ℕ} {a b : ℕ → ℂ} {t₀ : ℂ} {initial : MachineState}
    (s : MachineState) (h : RowsInv m pb qb a b t₀ initial j s) :
    RowsInv m pb qb a b t₀ initial (j + 1)
      (countedLoopBump (rowResult {s with pc := 4} (a j) (b j)) 1 2 3) := by
  have hMem := rowResult_memory {s with pc := 4} (a j) (b j) t₀ h.phaseRe h.phaseIm
  constructor
  · simpa [countedLoopBump, rowResult, storeState, productState, loadState] using h.count
  · simpa [countedLoopBump, rowResult, storeState, productState, loadState] using h.one
  · simp [countedLoopBump, rowResult, storeState, productState, loadState, h.left,
      Nat.mul_add, Nat.add_assoc]
  · simp [countedLoopBump, rowResult, storeState, productState, loadState, h.right,
      Nat.mul_add, Nat.add_assoc]
  · simp [countedLoopBump, rowResult, storeState, productState, loadState, h.output,
      Nat.mul_add]
  · simpa [countedLoopBump, rowResult, storeState, productState, loadState] using h.phaseRe
  · simpa [countedLoopBump, rowResult, storeState, productState, loadState] using h.phaseIm
  · intro i hi k hk
    change (rowResult {s with pc := 4} (a j) (b j)).memory (4 * i + k) = _
    rw [hMem, h.output]
    by_cases hij : i < j
    · rw [rowWritten_other _ _ _ _ _ (Or.inl (by omega))]
      exact h.rows i hij k hk
    · have hij' : i = j := by omega
      subst i
      exact rowWritten_values _ _ _ _ _ hk
  · intro addr hAddr
    change (rowResult {s with pc := 4} (a j) (b j)).memory addr = _
    rw [hMem, h.output, rowWritten_other _ _ _ _ _ (Or.inr (by omega))]
    exact h.outside addr (by omega)

theorem rows_body (m pb qb : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (initial : MachineState)
    (hP : 4 * m ≤ pb) (hQ : 4 * m ≤ qb)
    (hA : ∀ i < m, initial.memory (pb + 2 * i) = (a i).re ∧
      initial.memory (pb + 2 * i + 1) = (a i).im)
    (hB : ∀ i < m, initial.memory (qb + 2 * i) = (b i).re ∧
      initial.memory (qb + 2 * i + 1) = (b i).im)
    (j : ℕ) (s : MachineState) (hj : j < m)
    (h : RowsInv m pb qb a b t₀ initial j s) :
    execute nodeRowsProgram 22 {s with pc := 4} =
      some (rowResult {s with pc := 4} (a j) (b j)) := by
  apply row_execute {s with pc := 4} (a j) (b j) rfl h.one
  · change s.memory (s.indices 5) = _ ∧ s.memory (s.indices 5 + 1) = _
    rw [h.left]
    exact ⟨(h.outside _ (by omega)).trans (hA j hj).1,
      (h.outside _ (by omega)).trans (hA j hj).2⟩
  · change s.memory (s.indices 6) = _ ∧ s.memory (s.indices 6 + 1) = _
    rw [h.right]
    exact ⟨(h.outside _ (by omega)).trans (hB j hj).1,
      (h.outside _ (by omega)).trans (hB j hj).2⟩

def readyState (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 0}

theorem ready_execute (s : MachineState) (hpc : s.pc = 0) :
    execute nodeRowsProgram 3 s = some (readyState s) := by
  simp [execute, step, nodeRowsProgram, hpc, readyState]

theorem ready_invariant (m pb qb : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (s : MachineState)
    (hM : s.indices 0 = m) (hP : s.indices 5 = pb) (hQ : s.indices 6 = qb)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im) :
    RowsInv m pb qb a b t₀ s 0 (readyState s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, hRe, hIm, ?_, ?_⟩
  · simpa [readyState] using hM
  · simp [readyState]
  · simpa [readyState] using hP
  · simpa [readyState] using hQ
  · simp [readyState]
  · intro i hi
    omega
  · intros
    rfl

/-- Both input value arrays lie above the row output table. They may overlap
each other. Every row is computed from actual loads and a true complex product. -/
theorem nodeRowsProgram_correct (m pb qb : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (s : MachineState)
    (hP : 4 * m ≤ pb) (hQ : 4 * m ≤ qb) (hpc : s.pc = 0)
    (hM : s.indices 0 = m) (hPb : s.indices 5 = pb) (hQb : s.indices 6 = qb)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im)
    (hA : ∀ i < m, s.memory (pb + 2 * i) = (a i).re ∧ s.memory (pb + 2 * i + 1) = (a i).im)
    (hB : ∀ i < m, s.memory (qb + 2 * i) = (b i).re ∧ s.memory (qb + 2 * i + 1) = (b i).im) :
    ∃ t u, execute nodeRowsProgram t s = some u ∧ Halted nodeRowsProgram u ∧
      u.pc = 27 ∧ t ≤ 24 * m + 4 ∧ rowMemory m a (fun i => t₀ * b i) u.memory ∧
      (∀ addr, 4 * m ≤ addr → u.memory addr = s.memory addr) ∧
      u.indices 0 = m ∧ u.indices 3 = 4 * m ∧
      u.indices 5 = pb + 2 * m ∧ u.indices 6 = qb + 2 * m ∧
      (∀ r, 7 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → u.registers r = s.registers r) := by
  have hReady := ready_invariant m pb qb a b t₀ s hM hPb hQb hRe hIm
  obtain ⟨t, u, he, hp, hj, hlim, hone, hu, ht⟩ := countedLoop_execution
    nodeRowsProgram 1 0 2 3 4 26 27 m 22 (by decide) (by decide) (by decide) (by decide)
    (RowsInv m pb qb a b t₀ s)
    (fun j v hj hvpc hvj hvlim hvone hv => by
      refine ⟨22, rowResult {v with pc := 4} (a j) (b j),
        rows_body m pb qb a b t₀ s hP hQ hA hB j v hj hv, le_rfl, rfl, ?_, ?_, ?_,
        rowsInv_next v hv⟩
      · simpa [rowResult, storeState, productState, loadState] using hvj
      · simpa [rowResult, storeState, productState, loadState] using hvlim
      · simpa [rowResult, storeState, productState, loadState] using hvone)
    m 0 (readyState s) (by omega) rfl (by simp [readyState]) hReady.count hReady.one hReady
  have hAll := NLAScalarTrialSelector.execute_trans _ 3 t s (readyState s) u (ready_execute s hpc) he
  have hFinal : RowsInv m pb qb a b t₀ s m u := rowsInv_pc hu u.pc
  refine ⟨3 + t, u, hAll, ?_, hp, by omega, hFinal.rows, hFinal.outside, hFinal.count,
    hFinal.output, hFinal.left, hFinal.right, ?_, ?_⟩
  · simp [Halted, nodeRowsProgram, hp]
  · exact execute_keeps_large_indices nodeRowsProgram 7 _ s u nodeRowsProgram_index_writes hAll
  · exact execute_keeps_large_reals nodeRowsProgram 7 _ s u nodeRowsProgram_real_writes hAll

theorem nodeRowsProgram_in_caller (before after : Program) (stop : Instruction)
    (m pb qb : ℕ) (a b : ℕ → ℂ) (t₀ : ℂ) (s : MachineState)
    (hP : 4 * m ≤ pb) (hQ : 4 * m ≤ qb) (hpc : s.pc = before.length)
    (hM : s.indices 0 = m) (hPb : s.indices 5 = pb) (hQb : s.indices 6 = qb)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im)
    (hA : ∀ i < m, s.memory (pb + 2 * i) = (a i).re ∧ s.memory (pb + 2 * i + 1) = (a i).im)
    (hB : ∀ i < m, s.memory (qb + 2 * i) = (b i).re ∧ s.memory (qb + 2 * i + 1) = (b i).im) :
    ∃ t u, execute (embedProgram before nodeRowsProgram after stop) t s = some u ∧
      (embedProgram before nodeRowsProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 27 ∧ t ≤ 24 * m + 4 ∧ rowMemory m a (fun i => t₀ * b i) u.memory ∧
      (∀ addr, 4 * m ≤ addr → u.memory addr = s.memory addr) ∧
      u.indices 0 = m ∧ u.indices 3 = 4 * m ∧
      u.indices 5 = pb + 2 * m ∧ u.indices 6 = qb + 2 * m ∧
      (∀ r, 7 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, he, hh, hp, ht, hRows, hOutside, h0, h3, h5, h6, hi, hr⟩ :=
    nodeRowsProgram_correct m pb qb a b t₀ {s with pc := 0} hP hQ rfl hM hPb hQb hRe hIm hA hB
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before nodeRowsProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  exact ⟨t, relocateState before.length u, hRun,
    embedProgram_halt_target before nodeRowsProgram after stop u hh,
    congrArg (before.length + ·) hp, ht, hRows, hOutside, h0, h3, h5, h6, hi, hr⟩

end NLAEvaluatedNodeRows

end

/-! Actual fixed116-entry node preparation from polynomial coefficient and node words. -/

noncomputable section

namespace NLAPolynomialNodePreparation

set_option maxRecDepth 4096

open DeterministicSpectralRegularisation NLARealRegisterFrames NLAScalarTrialSelector

def qValueBase (m pb : ℕ) : ℕ := pb + 2 * m

def prepPrefix : Program := [
  .indexLiteral 1 0 1,
  .indexAdd 22 5 1 2,
  .indexLiteral 4 2 3,
  .indexMul 21 0 4 4,
  .indexAdd 21 20 21 5,
  .indexAdd 6 20 1 6]

def firstStop : Instruction := .indexLiteral 1 0 43
def secondStop : Instruction := .indexLiteral 1 0 85

def firstBridge : Program := [
  .indexAdd 0 8 1 44,
  .indexAdd 5 22 1 45,
  .indexAdd 15 18 1 46,
  .indexAdd 16 19 1 47,
  .indexAdd 6 21 1 48]

def secondBridge : Program := [
  .indexAdd 0 8 1 86,
  .indexAdd 5 20 1 87,
  .indexAdd 6 21 1 88]

def firstMapped : Program := NLAComplexPointEvaluation.pointEvaluationProgram.map
  (relocateInstruction 6 firstStop)
def secondMapped : Program := NLAComplexPointEvaluation.pointEvaluationProgram.map
  (relocateInstruction 48 secondStop)
def rowsMapped : Program := NLAEvaluatedNodeRows.nodeRowsProgram.map (relocateInstruction 88 .halt)

def secondPrefix : Program := prepPrefix ++ firstMapped ++ firstBridge
def rowsPrefix : Program := secondPrefix ++ secondMapped ++ secondBridge
def nodePreparationProgram : Program := rowsPrefix ++ rowsMapped

def firstContinuation : Program := firstBridge ++ secondMapped ++ secondBridge ++ rowsMapped
def secondContinuation : Program := secondBridge ++ rowsMapped

theorem prepPrefix_length : prepPrefix.length = 6 := by decide
theorem secondPrefix_length : secondPrefix.length = 48 := by decide
theorem rowsPrefix_length : rowsPrefix.length = 88 := by decide
theorem nodePreparationProgram_length : nodePreparationProgram.length = 116 := by decide

theorem program_as_first : nodePreparationProgram = embedProgram prepPrefix
    NLAComplexPointEvaluation.pointEvaluationProgram firstContinuation firstStop := by decide
theorem program_as_second : nodePreparationProgram = embedProgram secondPrefix
    NLAComplexPointEvaluation.pointEvaluationProgram secondContinuation secondStop := by decide
theorem program_as_rows : nodePreparationProgram = embedProgram rowsPrefix
    NLAEvaluatedNodeRows.nodeRowsProgram [] .halt := by decide

theorem nodePreparationProgram_index_writes : programIndexWritesBelow nodePreparationProgram 23 := by
  unfold programIndexWritesBelow
  decide
theorem nodePreparationProgram_real_writes : programRealWritesBelow nodePreparationProgram 10 := by
  unfold programRealWritesBelow
  decide

theorem nodePreparationProgram_keeps_budget : programKeepsIndex nodePreparationProgram 17 := by
  unfold programKeepsIndex
  decide

def readyState (s : MachineState) (m nodes pb : ℕ) : MachineState :=
  let ix := Function.update s.indices 1 0
  let ix := Function.update ix 22 nodes
  let ix := Function.update ix 4 2
  let ix := Function.update ix 21 (qValueBase m pb)
  {s with pc := 6, indices := Function.update ix 6 pb}

theorem ready_execute (s : MachineState) (m nodes pb : ℕ) (hpc : s.pc = 0)
    (hm : s.indices 0 = m) (hn : s.indices 5 = nodes) (hp : s.indices 20 = pb) :
    execute nodePreparationProgram 6 s = some (readyState s m nodes pb) := by
  simp [execute, step, nodePreparationProgram, rowsPrefix, secondPrefix, prepPrefix,
    hpc, hm, hn, hp, readyState, qValueBase, Nat.mul_comm, Function.update_idem]

structure Metadata (m nodes qb Dq pb : ℕ) (s : MachineState) : Prop where
  qCoefficients : s.indices 18 = qb
  qCount : s.indices 19 = Dq + 1
  pValues : s.indices 20 = pb
  qValues : s.indices 21 = qValueBase m pb
  nodes : s.indices 22 = nodes

theorem Metadata.transfer {m nodes qb Dq pb : ℕ} {s u : MachineState}
    (h : Metadata m nodes qb Dq pb s) (hi : ∀ r, 9 ≤ r → u.indices r = s.indices r) :
    Metadata m nodes qb Dq pb u :=
  ⟨(hi 18 (by decide)).trans h.qCoefficients, (hi 19 (by decide)).trans h.qCount,
    (hi 20 (by decide)).trans h.pValues, (hi 21 (by decide)).trans h.qValues,
    (hi 22 (by decide)).trans h.nodes⟩

theorem ready_metadata (s : MachineState) (m nodes qb Dq pb : ℕ)
    (hQ : s.indices 18 = qb) (hDq : s.indices 19 = Dq + 1) (hp : s.indices 20 = pb) :
    Metadata m nodes qb Dq pb (readyState s m nodes pb) := by
  constructor <;> simp [readyState, hQ, hDq, hp]

def secondInput (s : MachineState) (m nodes qb Dq pb : ℕ) : MachineState :=
  let ix := Function.update s.indices 1 0
  let ix := Function.update ix 0 m
  let ix := Function.update ix 5 nodes
  let ix := Function.update ix 15 qb
  let ix := Function.update ix 16 (Dq + 1)
  {s with pc := 48, indices := Function.update ix 6 (qValueBase m pb)}

theorem first_bridge_execute (s : MachineState) (m nodes qb Dq pb : ℕ)
    (hpc : s.pc = 42) (hCount : s.indices 8 = m) (h : Metadata m nodes qb Dq pb s) :
    execute nodePreparationProgram 6 s = some (secondInput s m nodes qb Dq pb) := by
  have h42 : nodePreparationProgram[42]? = some (.indexLiteral 1 0 43) := by decide
  have h43 : nodePreparationProgram[43]? = some (.indexAdd 0 8 1 44) := by decide
  have h44 : nodePreparationProgram[44]? = some (.indexAdd 5 22 1 45) := by decide
  have h45 : nodePreparationProgram[45]? = some (.indexAdd 15 18 1 46) := by decide
  have h46 : nodePreparationProgram[46]? = some (.indexAdd 16 19 1 47) := by decide
  have h47 : nodePreparationProgram[47]? = some (.indexAdd 6 21 1 48) := by decide
  simp [execute, step, hpc, h42, h43, h44, h45, h46, h47, hCount,
    h.nodes, h.qCoefficients, h.qCount, h.qValues, secondInput]

theorem secondInput_metadata (s : MachineState) (m nodes qb Dq pb : ℕ)
    (h : Metadata m nodes qb Dq pb s) :
    Metadata m nodes qb Dq pb (secondInput s m nodes qb Dq pb) := by
  constructor <;> simp [secondInput, h.qCoefficients, h.qCount, h.pValues, h.qValues, h.nodes]

def rowsInput (s : MachineState) (m pb : ℕ) : MachineState :=
  let ix := Function.update s.indices 1 0
  let ix := Function.update ix 0 m
  let ix := Function.update ix 5 pb
  {s with pc := 88, indices := Function.update ix 6 (qValueBase m pb)}

theorem second_bridge_execute (s : MachineState) (m nodes qb Dq pb : ℕ)
    (hpc : s.pc = 84) (hCount : s.indices 8 = m) (h : Metadata m nodes qb Dq pb s) :
    execute nodePreparationProgram 4 s = some (rowsInput s m pb) := by
  have h84 : nodePreparationProgram[84]? = some (.indexLiteral 1 0 85) := by decide
  have h85 : nodePreparationProgram[85]? = some (.indexAdd 0 8 1 86) := by decide
  have h86 : nodePreparationProgram[86]? = some (.indexAdd 5 20 1 87) := by decide
  have h87 : nodePreparationProgram[87]? = some (.indexAdd 6 21 1 88) := by decide
  simp [execute, step, hpc, h84, h85, h86, h87, hCount, h.pValues, h.qValues, rowsInput]

theorem buffer_disjoint {ob len ib size : ℕ} (h : ib + size ≤ ob) :
    Disjoint (Set.Ico ob (ob + len)) (Set.Ico ib (ib + size)) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  simp only [Set.mem_Ico] at ha hb
  omega

/-- All actual node values and row products are computed from ordinary stored
coefficients and node words. The output workspace is above every input array;
the four-word row table occupies [0,4m). No evaluated-value premise occurs. -/
theorem nodePreparationProgram_correct (m nodes cbP cbQ pb Dp Dq : ℕ)
    (p q : Polynomial ℂ) (ξ : ℕ → ℂ) (t₀ : ℂ) (s : MachineState)
    (hDp : p.natDegree ≤ Dp) (hDq : q.natDegree ≤ Dq)
    (hWorkspace : 4 * m ≤ pb) (hP : cbP + 2 * (Dp + 1) ≤ pb)
    (hQ : cbQ + 2 * (Dq + 1) ≤ pb) (hNodes : nodes + 2 * m ≤ pb)
    (hpc : s.pc = 0) (hm : s.indices 0 = m) (hNodeBase : s.indices 5 = nodes)
    (hPBase : s.indices 15 = cbP) (hPCount : s.indices 16 = Dp + 1)
    (hQBase : s.indices 18 = cbQ) (hQCount : s.indices 19 = Dq + 1)
    (hValueBase : s.indices 20 = pb)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u, execute nodePreparationProgram t s = some u ∧ Halted nodePreparationProgram u ∧
      u.pc = 115 ∧ t ≤ m * (14 * (Dp + 1) + 14 * (Dq + 1) + 60) + 32 ∧
      rowMemory m (fun i => p.eval (ξ i)) (fun i => t₀ * q.eval (ξ i)) u.memory ∧
      (∀ addr, 4 * m ≤ addr → (addr < pb ∨ pb + 4 * m ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ r, 23 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → u.registers r = s.registers r) := by
  let v := readyState s m nodes pb
  have hReady := ready_execute s m nodes pb hpc hm hNodeBase hValueBase
  have hMeta := ready_metadata s m nodes cbQ Dq pb hQBase hQCount hValueBase
  obtain ⟨a, hA, hAStop, hApc, hPValues, hAOut, hANodes, hACoeffs, hA0, hA5, hA6, hA8, hAi, hAr⟩ :=
    NLAComplexPointEvaluation.pointEvaluationProgram_eval_in_caller prepPrefix firstContinuation firstStop
      m Dp nodes pb cbP p ξ hDp v (by simp [v, readyState, prepPrefix_length])
      (by simpa [v, readyState] using hm) (by simpa [v, readyState] using hPCount)
      (by simpa [v, readyState] using hNodeBase) (by simp [v, readyState])
      (by simpa [v, readyState] using hPBase) hPCoeffs hNodeWords
      (buffer_disjoint hP) (buffer_disjoint hNodes)
  rw [← program_as_first] at hA
  have hApc' : a.pc = 42 := by simpa only [prepPrefix_length] using hApc
  have hMetaA := hMeta.transfer hAi
  let w := secondInput a m nodes cbQ Dq pb
  have hBridgeA := first_bridge_execute a m nodes cbQ Dq pb hApc' hA8 hMetaA
  have hMetaW := secondInput_metadata a m nodes cbQ Dq pb hMetaA
  have hQWords : ∀ k ≤ Dq, w.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      w.memory (cbQ + 2 * k + 1) = (q.coeff k).im := by
    intro k hk
    exact ⟨(hAOut _ (Or.inl (by omega))).trans (hQCoeffs k hk).1,
      (hAOut _ (Or.inl (by omega))).trans (hQCoeffs k hk).2⟩
  have hNodeWordsW : ∀ i < m, w.memory (nodes + 2 * i) = (ξ i).re ∧
      w.memory (nodes + 2 * i + 1) = (ξ i).im := by
    intro i hi
    exact ⟨(hANodes _ ⟨by omega, by omega⟩).trans (hNodeWords i hi).1,
      (hANodes _ ⟨by omega, by omega⟩).trans (hNodeWords i hi).2⟩
  obtain ⟨b, hB, hBStop, hBpc, hQValues, hBOut, hBNodes, hBCoeffs, hB0, hB5, hB6, hB8, hBi, hBr⟩ :=
    NLAComplexPointEvaluation.pointEvaluationProgram_eval_in_caller secondPrefix secondContinuation secondStop
      m Dq nodes (qValueBase m pb) cbQ q ξ hDq w (by simp [w, secondInput, secondPrefix_length])
      (by simp [w, secondInput]) (by simp [w, secondInput]) (by simp [w, secondInput])
      (by simp [w, secondInput]) (by simp [w, secondInput]) hQWords hNodeWordsW
      (buffer_disjoint (by unfold qValueBase; omega)) (buffer_disjoint (by unfold qValueBase; omega))
  rw [← program_as_second] at hB
  have hBpc' : b.pc = 84 := by simpa only [secondPrefix_length] using hBpc
  have hMetaB := hMetaW.transfer hBi
  let z := rowsInput b m pb
  have hBridgeB := second_bridge_execute b m nodes cbQ Dq pb hBpc' hB8 hMetaB
  have hPValuesZ : ∀ i < m, z.memory (pb + 2 * i) = (p.eval (ξ i)).re ∧
      z.memory (pb + 2 * i + 1) = (p.eval (ξ i)).im := by
    intro i hi
    exact ⟨(hBOut _ (Or.inl (by unfold qValueBase; omega))).trans (hPValues i hi).1,
      (hBOut _ (Or.inl (by unfold qValueBase; omega))).trans (hPValues i hi).2⟩
  have hZRe : z.registers 24 = t₀.re := (hBr 24 (by decide)).trans ((hAr 24 (by decide)).trans hRe)
  have hZIm : z.registers 25 = t₀.im := (hBr 25 (by decide)).trans ((hAr 25 (by decide)).trans hIm)
  obtain ⟨tr, u, hRows, hRowsHalt, hUpc, hRowsCost, hRowWords, hRowsOut, hU0, hU3, hU5, hU6, hUi, hUr⟩ :=
    NLAEvaluatedNodeRows.nodeRowsProgram_in_caller rowsPrefix [] .halt m pb (qValueBase m pb)
      (fun i => p.eval (ξ i)) (fun i => q.eval (ξ i)) t₀ z hWorkspace
      (by unfold qValueBase; omega) (by simp [z, rowsInput, rowsPrefix_length])
      (by simp [z, rowsInput]) (by simp [z, rowsInput]) (by simp [z, rowsInput])
      hZRe hZIm hPValuesZ hQValues
  rw [← program_as_rows] at hRows hRowsHalt
  have h1 := NLAScalarTrialSelector.execute_trans _ 6 (m * (14 * (Dp + 1) + 18) + 6) s v a hReady hA
  have h2 := NLAScalarTrialSelector.execute_trans _ (6 + (m * (14 * (Dp + 1) + 18) + 6))
    6 s a w h1 hBridgeA
  have h3 := NLAScalarTrialSelector.execute_trans _ (6 + (m * (14 * (Dp + 1) + 18) + 6) + 6)
    (m * (14 * (Dq + 1) + 18) + 6) s w b h2 hB
  have h4 := NLAScalarTrialSelector.execute_trans _
    (6 + (m * (14 * (Dp + 1) + 18) + 6) + 6 + (m * (14 * (Dq + 1) + 18) + 6)) 4 s b z h3 hBridgeB
  have hAll := NLAScalarTrialSelector.execute_trans _
    (6 + (m * (14 * (Dp + 1) + 18) + 6) + 6 + (m * (14 * (Dq + 1) + 18) + 6) + 4) tr s z u h4 hRows
  refine ⟨_, u, hAll, hRowsHalt, ?_, ?_, hRowWords, ?_, ?_, ?_⟩
  · simpa only [rowsPrefix_length] using hUpc
  · nlinarith only [hRowsCost]
  · intro addr hLow hOutside
    rw [hRowsOut addr hLow]
    change b.memory addr = s.memory addr
    have hOutsideQ : addr < qValueBase m pb ∨ qValueBase m pb + 2 * m ≤ addr := by
      unfold qValueBase
      omega
    rw [hBOut addr hOutsideQ]
    change a.memory addr = s.memory addr
    rw [hAOut addr (by omega)]
    rfl
  · exact execute_keeps_large_indices nodePreparationProgram 23 _ s u nodePreparationProgram_index_writes hAll
  · exact execute_keeps_large_reals nodePreparationProgram 10 _ s u nodePreparationProgram_real_writes hAll

theorem nodePreparationProgram_in_caller (before after : Program) (stop : Instruction)
    (m nodes cbP cbQ pb Dp Dq : ℕ) (p q : Polynomial ℂ) (ξ : ℕ → ℂ) (t₀ : ℂ) (s : MachineState)
    (hDp : p.natDegree ≤ Dp) (hDq : q.natDegree ≤ Dq)
    (hWorkspace : 4 * m ≤ pb) (hP : cbP + 2 * (Dp + 1) ≤ pb)
    (hQ : cbQ + 2 * (Dq + 1) ≤ pb) (hNodes : nodes + 2 * m ≤ pb)
    (hpc : s.pc = before.length) (hm : s.indices 0 = m) (hNodeBase : s.indices 5 = nodes)
    (hPBase : s.indices 15 = cbP) (hPCount : s.indices 16 = Dp + 1)
    (hQBase : s.indices 18 = cbQ) (hQCount : s.indices 19 = Dq + 1)
    (hValueBase : s.indices 20 = pb)
    (hRe : s.registers 24 = t₀.re) (hIm : s.registers 25 = t₀.im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u, execute (embedProgram before nodePreparationProgram after stop) t s = some u ∧
      (embedProgram before nodePreparationProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 115 ∧ t ≤ m * (14 * (Dp + 1) + 14 * (Dq + 1) + 60) + 32 ∧
      rowMemory m (fun i => p.eval (ξ i)) (fun i => t₀ * q.eval (ξ i)) u.memory ∧
      (∀ addr, 4 * m ≤ addr → (addr < pb ∨ pb + 4 * m ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ r, 23 ≤ r → u.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → u.registers r = s.registers r) := by
  obtain ⟨t, u, he, hh, hp, ht, hRows, hOutside, hi, hr⟩ :=
    nodePreparationProgram_correct m nodes cbP cbQ pb Dp Dq p q ξ t₀ {s with pc := 0}
      hDp hDq hWorkspace hP hQ hNodes rfl hm hNodeBase hPBase hPCount hQBase hQCount hValueBase
      hRe hIm hPCoeffs hQCoeffs hNodeWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before nodePreparationProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  exact ⟨t, relocateState before.length u, hRun,
    embedProgram_halt_target before nodePreparationProgram after stop u hh,
    congrArg (before.length + ·) hp, ht, hRows, hOutside, hi, hr⟩

end NLAPolynomialNodePreparation

end

/-! Actual fixed300-entry composed phase and node-safe trial program from raw coefficient arrays. -/

noncomputable section

namespace NLAPhaseNodeMachine

set_option maxRecDepth 8192

open DeterministicSpectralRegularisation NLAScalarNodeAvoidance NLAScalarTrialSelector
open NLARealRegisterFrames

def phaseStop : Instruction := .copy 24 8 120
def preparationStop : Instruction := .indexLiteral 6 0 247
def selectionStop : Instruction := .mul 8 24 4 298

def phaseBridge : Program := [
  .copy 25 9 121,
  .indexLiteral 1 2 122,
  .indexMul 20 16 1 123,
  .indexAdd 20 15 20 124,
  .indexLiteral 1 0 125,
  .indexAdd 15 23 1 126,
  .indexAdd 16 24 1 127,
  .indexAdd 5 25 1 128,
  .indexAdd 0 26 1 129,
  .indexAdd 18 29 1 130,
  .indexAdd 19 30 1 131]

def preparationBridge : Program := [
  .indexAdd 1 26 6 248,
  .copy 14 26 249]

def finalSuffix : Program := [.mul 9 25 4 299, .halt]

def mappedPhase : Program := NLAOrdinaryPhaseMachine.phaseProgram.map (relocateInstruction 0 phaseStop)
def mappedPreparation : Program := NLAPolynomialNodePreparation.nodePreparationProgram.map
  (relocateInstruction 131 preparationStop)
def mappedSelection : Program := NLAGeneralTrialSelector.generalSelectorProgram.map
  (relocateInstruction 249 selectionStop)

def preparationPrefix : Program := mappedPhase ++ phaseBridge
def selectionPrefix : Program := preparationPrefix ++ mappedPreparation ++ preparationBridge
def combinedProgram : Program := selectionPrefix ++ mappedSelection ++ finalSuffix

def preparationContinuation : Program := preparationBridge ++ mappedSelection ++ finalSuffix
def phaseContinuation : Program := phaseBridge ++ mappedPreparation ++ preparationContinuation

theorem preparationPrefix_length : preparationPrefix.length = 131 := by decide
theorem selectionPrefix_length : selectionPrefix.length = 249 := by decide
theorem combinedProgram_length : combinedProgram.length = 300 := by decide

theorem program_as_phase : combinedProgram = embedProgram [] NLAOrdinaryPhaseMachine.phaseProgram
    phaseContinuation phaseStop := by decide
theorem program_as_preparation : combinedProgram = embedProgram preparationPrefix
    NLAPolynomialNodePreparation.nodePreparationProgram preparationContinuation preparationStop := by decide
theorem program_as_selection : combinedProgram = embedProgram selectionPrefix
    NLAGeneralTrialSelector.generalSelectorProgram finalSuffix selectionStop := by decide

theorem combinedProgram_index_writes : programIndexWritesBelow combinedProgram 23 := by
  unfold programIndexWritesBelow
  decide
theorem combinedProgram_real_writes : programRealWritesBelow combinedProgram 26 := by
  unfold programRealWritesBelow
  decide
theorem combinedProgram_keeps_budget : programKeepsIndex combinedProgram 17 := by
  unfold programKeepsIndex
  decide
theorem combinedProgram_keeps_c0_re : programKeepsReal combinedProgram 20 := by
  unfold programKeepsReal
  decide
theorem combinedProgram_keeps_c0_im : programKeepsReal combinedProgram 21 := by
  unfold programKeepsReal
  decide

structure DataIndices (m nodes cbP Dp cbQ Dq : ℕ) (s : MachineState) : Prop where
  pBase : s.indices 23 = cbP
  pCount : s.indices 24 = Dp + 1
  nodeBase : s.indices 25 = nodes
  rowCount : s.indices 26 = m
  qBase : s.indices 29 = cbQ
  qCount : s.indices 30 = Dq + 1

theorem DataIndices.transfer {m nodes cbP Dp cbQ Dq : ℕ} {s u : MachineState}
    (h : DataIndices m nodes cbP Dp cbQ Dq s) (hi : ∀ r, 23 ≤ r → u.indices r = s.indices r) :
    DataIndices m nodes cbP Dp cbQ Dq u :=
  ⟨(hi 23 (by decide)).trans h.pBase, (hi 24 (by decide)).trans h.pCount,
    (hi 25 (by decide)).trans h.nodeBase, (hi 26 (by decide)).trans h.rowCount,
    (hi 29 (by decide)).trans h.qBase, (hi 30 (by decide)).trans h.qCount⟩

def preparationInput (s : MachineState) (Dg cbG m nodes cbP Dp cbQ Dq : ℕ) : MachineState :=
  let ix := Function.update s.indices 1 2
  let ix := Function.update ix 20 (NLAOrdinaryPhaseMachine.pointBase Dg cbG)
  let ix := Function.update ix 1 0
  let ix := Function.update ix 15 cbP
  let ix := Function.update ix 16 (Dp + 1)
  let ix := Function.update ix 5 nodes
  let ix := Function.update ix 0 m
  let ix := Function.update ix 18 cbQ
  let ix := Function.update ix 19 (Dq + 1)
  {s with
    pc := 131
    indices := ix
    registers := Function.update (Function.update s.registers 24 (s.registers 8)) 25 (s.registers 9)}

theorem phase_bridge_execute (s : MachineState) (Dg cbG m nodes cbP Dp cbQ Dq : ℕ)
    (hpc : s.pc = 119) (hBase : s.indices 15 = cbG) (hCount : s.indices 16 = Dg + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s) :
    execute combinedProgram 12 s = some (preparationInput s Dg cbG m nodes cbP Dp cbQ Dq) := by
  have h119 : combinedProgram[119]? = some (.copy 24 8 120) := by decide
  have h120 : combinedProgram[120]? = some (.copy 25 9 121) := by decide
  have h121 : combinedProgram[121]? = some (.indexLiteral 1 2 122) := by decide
  have h122 : combinedProgram[122]? = some (.indexMul 20 16 1 123) := by decide
  have h123 : combinedProgram[123]? = some (.indexAdd 20 15 20 124) := by decide
  have h124 : combinedProgram[124]? = some (.indexLiteral 1 0 125) := by decide
  have h125 : combinedProgram[125]? = some (.indexAdd 15 23 1 126) := by decide
  have h126 : combinedProgram[126]? = some (.indexAdd 16 24 1 127) := by decide
  have h127 : combinedProgram[127]? = some (.indexAdd 5 25 1 128) := by decide
  have h128 : combinedProgram[128]? = some (.indexAdd 0 26 1 129) := by decide
  have h129 : combinedProgram[129]? = some (.indexAdd 18 29 1 130) := by decide
  have h130 : combinedProgram[130]? = some (.indexAdd 19 30 1 131) := by decide
  simp [execute, step, hpc, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128,
    h129, h130, hBase, hCount, hData.pBase, hData.pCount, hData.nodeBase, hData.rowCount,
    hData.qBase, hData.qCount, preparationInput, NLAOrdinaryPhaseMachine.pointBase,
    Nat.mul_comm, Function.update_idem]

def selectionInput (s : MachineState) (m : ℕ) (D : ℝ) : MachineState :=
  {s with
    pc := 249
    indices := Function.update (Function.update s.indices 6 0) 1 m
    registers := Function.update s.registers 14 D}

theorem preparation_bridge_execute (s : MachineState) (m : ℕ) (D : ℝ)
    (hpc : s.pc = 246) (hm : s.indices 26 = m) (hD : s.registers 26 = D) :
    execute combinedProgram 3 s = some (selectionInput s m D) := by
  have h246 : combinedProgram[246]? = some (.indexLiteral 6 0 247) := by decide
  have h247 : combinedProgram[247]? = some (.indexAdd 1 26 6 248) := by decide
  have h248 : combinedProgram[248]? = some (.copy 14 26 249) := by decide
  simp [execute, step, hpc, h246, h247, h248, hm, hD, selectionInput]

def rescaledState (s : MachineState) : MachineState :=
  {s with
    pc := 299
    registers := Function.update (Function.update s.registers 8
      (s.registers 24 * s.registers 4)) 9 (s.registers 25 * s.registers 4)}

theorem rescale_execute (s : MachineState) (hpc : s.pc = 295) :
    execute combinedProgram 2 s = some (rescaledState s) := by
  have h295 : combinedProgram[295]? = some (.mul 8 24 4 298) := by decide
  have h298 : combinedProgram[298]? = some (.mul 9 25 4 299) := by decide
  simp [execute, step, hpc, h295, h298, rescaledState]

def phaseValue (s : MachineState) : ℂ := ⟨s.registers 24, s.registers 25⟩
def outputValue (s : MachineState) : ℂ := ⟨s.registers 8, s.registers 9⟩

def combinedWork (n m Dg Dp Dq : ℕ) : ℕ :=
  27000 * (Dg + 1) ^ 2 + (m * (14 * (Dp + 1) + 14 * (Dq + 1) + 60) + 32) +
    (16 + (2 * n + 1) * (22 * m + 7)) + 17

theorem preparationInput_data (s : MachineState) (Dg cbG m nodes cbP Dp cbQ Dq : ℕ)
    (h : DataIndices m nodes cbP Dp cbQ Dq s) :
    DataIndices m nodes cbP Dp cbQ Dq (preparationInput s Dg cbG m nodes cbP Dp cbQ Dq) :=
  h.transfer (by
    intro r hr
    simp only [preparationInput]
    repeat rw [Function.update_of_ne (by omega)])

theorem total_cost_bound (n m Dg Dp Dq tg tp ts : ℕ)
    (hG : tg ≤ 27000 * (Dg + 1) ^ 2)
    (hP : tp ≤ m * (14 * (Dp + 1) + 14 * (Dq + 1) + 60) + 32)
    (hS : ts ≤ 16 + (2 * n + 1) * (22 * m + 7)) :
    tg + 12 + tp + 3 + ts + 2 ≤ combinedWork n m Dg Dp Dq := by
  unfold combinedWork
  omega

/-- The complete coefficient-and-node-input contract. The phase polynomial
g may be an ordinary discriminant or a later Taylor-weighted polynomial.
There are no supplied samples, evaluated-node rows, or selection witnesses. -/
theorem combinedProgram_correct (n m Dg Dp Dq cbG cbP cbQ nodes : ℕ)
    (g p q : Polynomial ℂ) (ξ : ℕ → ℂ) (h D : ℝ) (s : MachineState)
    (hm : m ≤ n) (hD : 1 ≤ D) (hSpacing : 4 * (n : ℝ) ≤ D)
    (hGdegree : g.natDegree ≤ Dg) (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hh : 0 < h) (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ cbG) (hPTop : cbP + 2 * (Dp + 1) ≤ cbG)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ cbG) (hNodeTop : nodes + 2 * m ≤ cbG)
    (hpc : s.pc = 0) (hGBase : s.indices 15 = cbG) (hGCount : s.indices 16 = Dg + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s)
    (hRadius : s.registers 10 = h) (hDenominator : s.registers 26 = D)
    (hGCoeffs : ∀ k ≤ Dg, s.memory (cbG + 2 * k) = (g.coeff k).re ∧
      s.memory (cbG + 2 * k + 1) = (g.coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u j, execute combinedProgram t s = some u ∧ Halted combinedProgram u ∧ u.pc = 299 ∧
      t ≤ combinedWork n m Dg Dp Dq ∧ j ≤ 2 * n ∧ u.indices 3 = j ∧
      u.registers 4 = trialScale D j ∧ ‖phaseValue u‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' Metric.sphere 0 h) ≤
        ‖g.eval (phaseValue u)‖ ∧ outputValue u = phaseValue u * (trialScale D j : ℂ) ∧
      (∀ i < m, ‖p.eval (ξ i)‖ / (10 * D) ≤
        ‖(p - Polynomial.C (outputValue u) * q).eval (ξ i)‖) ∧
      (∀ addr, 4 * m ≤ addr →
        (addr < NLAOrdinaryPhaseMachine.pointBase Dg cbG ∨
          NLAOrdinaryPhaseMachine.pointBase Dg cbG +
            4 * (NLAOrdinaryPhaseMachine.sampleCount Dg + m) ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ r, 23 ≤ r → u.indices r = s.indices r) ∧ u.indices 17 = s.indices 17 ∧
      (∀ r, 26 ≤ r → u.registers r = s.registers r) ∧
      u.registers 20 = s.registers 20 ∧ u.registers 21 = s.registers 21 := by
  obtain ⟨tg, a, hPhase, hPhaseStop, hApc, hPhaseCost, hNorm, hNear, hPhaseOut, hAi, hAr⟩ :=
    NLAOrdinaryPhaseMachine.phaseProgram_in_caller [] phaseContinuation phaseStop s g Dg cbG h
      hGdegree hh hpc hGBase hGCount hRadius hGCoeffs
  rw [← program_as_phase] at hPhase
  have hApc' : a.pc = 119 := by simpa using hApc
  have hDataA := hData.transfer (fun r hr => hAi r (by omega))
  have hAGBase : a.indices 15 = cbG := (hAi 15 (by decide)).trans hGBase
  have hAGCount : a.indices 16 = Dg + 1 := (hAi 16 (by decide)).trans hGCount
  let t₀ := NLAOrdinaryPhaseMachine.outputValue a
  let b := preparationInput a Dg cbG m nodes cbP Dp cbQ Dq
  have hAB := phase_bridge_execute a Dg cbG m nodes cbP Dp cbQ Dq hApc' hAGBase hAGCount hDataA
  have hDataB := preparationInput_data a Dg cbG m nodes cbP Dp cbQ Dq hDataA
  have hPWordsB : ∀ k ≤ Dp, b.memory (cbP + 2 * k) = (p.coeff k).re ∧
      b.memory (cbP + 2 * k + 1) = (p.coeff k).im := by
    intro k hk
    exact ⟨(hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hPCoeffs k hk).1,
      (hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hPCoeffs k hk).2⟩
  have hQWordsB : ∀ k ≤ Dq, b.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      b.memory (cbQ + 2 * k + 1) = (q.coeff k).im := by
    intro k hk
    exact ⟨(hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hQCoeffs k hk).1,
      (hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hQCoeffs k hk).2⟩
  have hNodesB : ∀ i < m, b.memory (nodes + 2 * i) = (ξ i).re ∧
      b.memory (nodes + 2 * i + 1) = (ξ i).im := by
    intro i hi
    exact ⟨(hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hNodeWords i hi).1,
      (hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hNodeWords i hi).2⟩
  obtain ⟨tp, c, hPrep, hPrepStop, hCpc, hPrepCost, hRows, hPrepOut, hCi, hCr⟩ :=
    NLAPolynomialNodePreparation.nodePreparationProgram_in_caller preparationPrefix preparationContinuation
      preparationStop m nodes cbP cbQ (NLAOrdinaryPhaseMachine.pointBase Dg cbG) Dp Dq p q ξ t₀ b
      hPdegree hQdegree (by unfold NLAOrdinaryPhaseMachine.pointBase; omega)
      (by unfold NLAOrdinaryPhaseMachine.pointBase; omega)
      (by unfold NLAOrdinaryPhaseMachine.pointBase; omega)
      (by unfold NLAOrdinaryPhaseMachine.pointBase; omega)
      (by simp [b, preparationInput, preparationPrefix_length])
      (by simp [b, preparationInput]) (by simp [b, preparationInput])
      (by simp [b, preparationInput]) (by simp [b, preparationInput])
      (by simp [b, preparationInput]) (by simp [b, preparationInput])
      (by simp [b, preparationInput]) (by simp [b, preparationInput, t₀, NLAOrdinaryPhaseMachine.outputValue])
      (by simp [b, preparationInput, t₀, NLAOrdinaryPhaseMachine.outputValue])
      hPWordsB hQWordsB hNodesB
  rw [← program_as_preparation] at hPrep
  have hCpc' : c.pc = 246 := by simpa only [preparationPrefix_length] using hCpc
  have hDataC := hDataB.transfer hCi
  have hDWordC : c.registers 26 = D :=
    (hCr 26 (by decide)).trans ((hAr 26 (by decide)).trans hDenominator)
  let d := selectionInput c m D
  have hCD := preparation_bridge_execute c m D hCpc' hDataC.rowCount hDWordC
  obtain ⟨ts, e, j, hSelect, hSelectStop, hEpc, hSelectCost, hj, hIndex, hScale, hMem, hGood, hEi, hEr⟩ :=
    NLAGeneralTrialSelector.general_selector_in_caller selectionPrefix finalSuffix selectionStop
      n m hm D hD hSpacing (fun i => p.eval (ξ i)) (fun i => t₀ * q.eval (ξ i)) hNonzero d
      (by simp [d, selectionInput, selectionPrefix_length]) (by simp [d, selectionInput])
      (by simp [d, selectionInput]) hRows
  rw [← program_as_selection] at hSelect
  have hEpc' : e.pc = 295 := by simpa only [selectionPrefix_length] using hEpc
  have h24 : e.registers 24 = t₀.re := by
    simpa [d, selectionInput, b, preparationInput, t₀, NLAOrdinaryPhaseMachine.outputValue] using
      (hEr 24 (by decide)).trans (hCr 24 (by decide))
  have h25 : e.registers 25 = t₀.im := by
    simpa [d, selectionInput, b, preparationInput, t₀, NLAOrdinaryPhaseMachine.outputValue] using
      (hEr 25 (by decide)).trans (hCr 25 (by decide))
  have hFinalPhase : phaseValue (rescaledState e) = t₀ := by
    apply Complex.ext <;> simp [phaseValue, rescaledState, h24, h25]
  have hFinalOutput : outputValue (rescaledState e) = t₀ * (trialScale D j : ℂ) := by
    apply Complex.ext <;> simp [outputValue, rescaledState, h24, h25, hScale, Complex.mul_re, Complex.mul_im]
  have h1 := NLAScalarTrialSelector.execute_trans _ tg 12 s a b hPhase hAB
  have h2 := NLAScalarTrialSelector.execute_trans _ (tg + 12) tp s b c h1 hPrep
  have h3 := NLAScalarTrialSelector.execute_trans _ (tg + 12 + tp) 3 s c d h2 hCD
  have h4 := NLAScalarTrialSelector.execute_trans _ (tg + 12 + tp + 3) ts s d e h3 hSelect
  have hAll := NLAScalarTrialSelector.execute_trans _ (tg + 12 + tp + 3 + ts) 2 s e
    (rescaledState e) h4 (rescale_execute e hEpc')
  refine ⟨_, rescaledState e, j, hAll, ?_, rfl,
    total_cost_bound n m Dg Dp Dq tg tp ts hPhaseCost hPrepCost hSelectCost, hj,
    hIndex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h299 : combinedProgram[299]? = some .halt := by decide
    exact h299
  · simpa [rescaledState] using hScale
  · simpa only [hFinalPhase] using hNorm
  · simpa only [hFinalPhase] using hNear
  · simpa only [hFinalPhase] using hFinalOutput
  · intro i hi
    have hPoly : (p - Polynomial.C (outputValue (rescaledState e)) * q).eval (ξ i) =
        trialValue D j (p.eval (ξ i)) (t₀ * q.eval (ξ i)) := by
      rw [hFinalOutput]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, trialValue]
      ring
    rw [hPoly]
    exact hGood i hi
  · intro addr hLow hOutside
    change e.memory addr = s.memory addr
    rw [hMem]
    change c.memory addr = s.memory addr
    rw [hPrepOut addr hLow (by omega)]
    change a.memory addr = s.memory addr
    apply hPhaseOut
    rcases hOutside with hOutside | hOutside
    · exact Or.inl hOutside
    · exact Or.inr (by unfold NLAOrdinaryPhaseMachine.valueBase; omega)
  · exact execute_keeps_large_indices combinedProgram 23 _ s _ combinedProgram_index_writes hAll
  · exact execute_keeps_index combinedProgram 17 _ s _ combinedProgram_keeps_budget hAll
  · exact execute_keeps_large_reals combinedProgram 26 _ s _ combinedProgram_real_writes hAll
  · exact execute_keeps_real combinedProgram 20 _ s _ combinedProgram_keeps_c0_re hAll
  · exact execute_keeps_real combinedProgram 21 _ s _ combinedProgram_keeps_c0_im hAll

theorem combinedProgram_in_caller (before after : Program) (stop : Instruction)
    (n m Dg Dp Dq cbG cbP cbQ nodes : ℕ) (g p q : Polynomial ℂ) (ξ : ℕ → ℂ)
    (h D : ℝ) (s : MachineState) (hm : m ≤ n) (hD : 1 ≤ D) (hSpacing : 4 * (n : ℝ) ≤ D)
    (hGdegree : g.natDegree ≤ Dg) (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hh : 0 < h) (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ cbG) (hPTop : cbP + 2 * (Dp + 1) ≤ cbG)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ cbG) (hNodeTop : nodes + 2 * m ≤ cbG)
    (hpc : s.pc = before.length) (hGBase : s.indices 15 = cbG) (hGCount : s.indices 16 = Dg + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s)
    (hRadius : s.registers 10 = h) (hDenominator : s.registers 26 = D)
    (hGCoeffs : ∀ k ≤ Dg, s.memory (cbG + 2 * k) = (g.coeff k).re ∧
      s.memory (cbG + 2 * k + 1) = (g.coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u j, execute (embedProgram before combinedProgram after stop) t s = some u ∧
      (embedProgram before combinedProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 299 ∧ t ≤ combinedWork n m Dg Dp Dq ∧ j ≤ 2 * n ∧
      u.indices 3 = j ∧ u.registers 4 = trialScale D j ∧ ‖phaseValue u‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' Metric.sphere 0 h) ≤
        ‖g.eval (phaseValue u)‖ ∧ outputValue u = phaseValue u * (trialScale D j : ℂ) ∧
      (∀ i < m, ‖p.eval (ξ i)‖ / (10 * D) ≤
        ‖(p - Polynomial.C (outputValue u) * q).eval (ξ i)‖) ∧
      (∀ addr, 4 * m ≤ addr →
        (addr < NLAOrdinaryPhaseMachine.pointBase Dg cbG ∨
          NLAOrdinaryPhaseMachine.pointBase Dg cbG +
            4 * (NLAOrdinaryPhaseMachine.sampleCount Dg + m) ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ r, 23 ≤ r → u.indices r = s.indices r) ∧ u.indices 17 = s.indices 17 ∧
      (∀ r, 26 ≤ r → u.registers r = s.registers r) ∧
      u.registers 20 = s.registers 20 ∧ u.registers 21 = s.registers 21 := by
  have hData0 : DataIndices m nodes cbP Dp cbQ Dq {s with pc := 0} :=
    hData.transfer (by intros; rfl)
  obtain ⟨t, u, j, he, hh', hp, ht, hj, hIndex, hScale, hNorm, hNear, hOutput, hGood,
      hMem, hI, hA, hR, hCRe, hCIm⟩ :=
    combinedProgram_correct n m Dg Dp Dq cbG cbP cbQ nodes g p q ξ h D {s with pc := 0}
      hm hD hSpacing hGdegree hPdegree hQdegree hh hNonzero hClear hPTop hQTop hNodeTop
      rfl hGBase hGCount hData0 hRadius hDenominator hGCoeffs hPCoeffs hQCoeffs hNodeWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before combinedProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  exact ⟨t, relocateState before.length u, j, hRun,
    embedProgram_halt_target before combinedProgram after stop u hh', congrArg (before.length + ·) hp,
    ht, hj, hIndex, hScale, hNorm, hNear, hOutput, hGood, hMem, hI, hA, hR, hCRe, hCIm⟩

end NLAPhaseNodeMachine

end

/-! Actual fixed305-entry ordinary source phase trial with computed denominator, true retention and charged quadratic cost. -/

noncomputable section

namespace NLAOrdinaryPhaseNode

set_option maxRecDepth 8192

open DeterministicSpectralRegularisation NLAScalarNodeAvoidance NLAPhaseNodeMachine
open NLAPolynomialCircleBounds NLARadialTrialRetention Set Metric

/-- A reused proof of the source derivative cap, now with the pure analytic
core and the existing aggregate radial lemmas as its only dependencies. -/
theorem actual_radial_derivative_bound (n : ℕ) (hn : 2 ≤ n) (g : Polynomial ℂ) (Dg : ℕ)
    (hDegree : g.natDegree ≤ Dg) (h M : ℝ) (hh : 0 < h) (hM : 0 ≤ M)
    (hCircle : ∀ z : ℂ, ‖z‖ = h → ‖g.eval z‖ ≤ M) :
    ∀ z ∈ closedBall (0 : ℂ) (expandedRadius n h),
      ‖g.derivative.eval z‖ ≤ derivativeCap n Dg M h := by
  have hu := increment_pos n hn
  have hR : h ≤ expandedRadius n h := by dsimp only [expandedRadius]; nlinarith
  have hRpos := hh.trans_le hR
  have hRatio : expandedRadius n h / h = 1 + radialIncrement n := by
    dsimp only [expandedRadius]
    field_simp
  have hOuter : ∀ w : ℂ, ‖w‖ = expandedRadius n h →
      ‖g.eval w‖ ≤ (1 + radialIncrement n) ^ Dg * M := by
    intro w hw
    have hBound := circle_exterior g Dg hDegree h M hh hCircle w (by simpa only [hw] using hR)
    simpa only [hw, hRatio] using hBound
  intro z hz
  have hz' : ‖z‖ ≤ expandedRadius n h := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hBernstein := disk_bernstein g Dg hDegree (expandedRadius n h)
    ((1 + radialIncrement n) ^ Dg * M) hRpos hOuter z hz'
  apply hBernstein.trans
  dsimp only [derivativeCap]
  have hNumerator : 0 ≤ (Dg : ℝ) * ((1 + radialIncrement n) ^ Dg * M) := by positivity
  convert div_le_div_of_nonneg_left hNumerator hh hR using 1
  ring

/-- Actual compact-circle bounds discharge M as well as the derivative cap.
In particular, this allows zero polynomials and does not assume an oracle max. -/
theorem all_trials_retain_supremum (n Dg : ℕ) (hn : 2 ≤ n) (hDg : Dg ≤ 2 * n - 2)
    (g : Polynomial ℂ) (hDegree : g.natDegree ≤ Dg) (h : ℝ) (hh : 0 < h)
    (t₀ : ℂ) (ht₀ : ‖t₀‖ = h)
    (hNear : (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' sphere 0 h) ≤ ‖g.eval t₀‖) :
    ∀ j : ℕ, j ≤ 2 * n →
      (9 / 10 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' sphere 0 h) ≤
        ‖g.eval (trialParameter n t₀ j)‖ := by
  obtain ⟨z, hz, hMax⟩ := NLACirclePhaseSampling.exists_polynomial_circle_max g h hh
  let S : Set ℝ := (fun w : ℂ => ‖g.eval w‖) '' sphere 0 h
  let M := ‖g.eval z‖
  have hMember : M ∈ S := ⟨z, by simpa [mem_sphere, dist_zero_right] using hz, rfl⟩
  have hUpper : ∀ x ∈ S, x ≤ M := by
    rintro x ⟨w, hw, rfl⟩
    exact hMax w (by simpa [mem_sphere, dist_zero_right] using hw)
  have hSupLe : sSup S ≤ M := csSup_le ⟨M, hMember⟩ hUpper
  have hLeSup : M ≤ sSup S := le_csSup ⟨M, hUpper⟩ hMember
  have hInitial : (49 / 50 : ℝ) * M ≤ ‖g.eval t₀‖ :=
    (mul_le_mul_of_nonneg_left hLeSup (by norm_num)).trans hNear
  have hTrial := polynomial_all_trials_retain n Dg hn hDg g M h (norm_nonneg _) hh t₀ ht₀ hInitial
    (actual_radial_derivative_bound n hn g Dg hDegree h M hh (norm_nonneg _) hMax)
  intro j hj
  exact (mul_le_mul_of_nonneg_left hSupLe (by norm_num)).trans (hTrial j hj)

def denominatorPrefix : Program := [
  .indexToReal 26 27 1,
  .mul 26 26 26 2,
  .mul 26 26 26 3,
  .literal 14 1000 4,
  .mul 26 26 14 5]

def ordinaryProgram : Program := embedProgram denominatorPrefix combinedProgram [] .halt

theorem denominatorPrefix_length : denominatorPrefix.length = 5 := by decide
theorem ordinaryProgram_length : ordinaryProgram.length = 305 := by decide

def denominatorState (s : MachineState) (n : ℕ) : MachineState :=
  let x : ℝ := n
  let re := Function.update s.registers 26 x
  let re := Function.update re 26 (x * x)
  let re := Function.update re 26 ((x * x) * (x * x))
  let re := Function.update re 14 1000
  {s with
    pc := 5
    registers := Function.update re 26 (((x * x) * (x * x)) * 1000)}

theorem denominator_execute (s : MachineState) (n : ℕ) (hpc : s.pc = 0) (hn : s.indices 27 = n) :
    execute ordinaryProgram 5 s = some (denominatorState s n) := by
  simp [execute, step, ordinaryProgram, embedProgram, denominatorPrefix,
    hpc, hn, denominatorState, Function.update_idem]

theorem denominatorState_word (s : MachineState) (n : ℕ) :
    (denominatorState s n).registers 26 = denominator n := by
  simp only [denominatorState, Function.update_self, denominator]
  ring

theorem ordinary_cost (n m Dg Dp Dq : ℕ) (hn : 2 ≤ n) (hm : m ≤ n)
    (hDg : Dg ≤ 2 * n - 2) (hDp : Dp ≤ n) (hDq : Dq ≤ n) :
    5 + combinedWork n m Dg Dp Dq ≤ 110000 * n ^ 2 := by
  have hK : Dg + 1 ≤ 2 * n := by omega
  have hSquare : (Dg + 1) ^ 2 ≤ (2 * n) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hK hK
  have hProduct : m * (14 * (Dp + 1) + 14 * (Dq + 1) + 60) ≤ n * (28 * (n + 1) + 60) :=
    Nat.mul_le_mul hm (by omega)
  have hSelector := NLAGeneralTrialSelector.quadratic_cost n m hn hm
  unfold combinedWork
  nlinarith only [hSquare, hProduct, hSelector, hn, Nat.zero_le n]

/-- Source-facing ordinary phase and safe trial from raw coefficient and
node words. Even the trial denominator is actually constructed from n. -/
theorem ordinaryProgram_correct (n m Dg Dp Dq cbG cbP cbQ nodes : ℕ)
    (g p q : Polynomial ℂ) (ξ : ℕ → ℂ) (h : ℝ) (s : MachineState)
    (hn : 2 ≤ n) (hm : m ≤ n) (hDg : Dg ≤ 2 * n - 2) (hDp : Dp ≤ n) (hDq : Dq ≤ n)
    (hGdegree : g.natDegree ≤ Dg) (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hh : 0 < h) (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ cbG) (hPTop : cbP + 2 * (Dp + 1) ≤ cbG)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ cbG) (hNodeTop : nodes + 2 * m ≤ cbG)
    (hpc : s.pc = 0) (hN : s.indices 27 = n)
    (hGBase : s.indices 15 = cbG) (hGCount : s.indices 16 = Dg + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s) (hRadius : s.registers 10 = h)
    (hGCoeffs : ∀ k ≤ Dg, s.memory (cbG + 2 * k) = (g.coeff k).re ∧
      s.memory (cbG + 2 * k + 1) = (g.coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u j, execute ordinaryProgram t s = some u ∧ Halted ordinaryProgram u ∧ u.pc = 304 ∧
      t ≤ 110000 * n ^ 2 ∧ j ≤ 2 * n ∧ u.indices 3 = j ∧
      u.registers 4 = 1 + (j : ℝ) / (1000 * (n : ℝ) ^ 4) ∧
      u.registers 26 = 1000 * (n : ℝ) ^ 4 ∧ ‖phaseValue u‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' sphere 0 h) ≤ ‖g.eval (phaseValue u)‖ ∧
      outputValue u = trialParameter n (phaseValue u) j ∧
      (9 / 10 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' sphere 0 h) ≤ ‖g.eval (outputValue u)‖ ∧
      (∀ i < m, ‖p.eval (ξ i)‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖(p - Polynomial.C (outputValue u) * q).eval (ξ i)‖) ∧
      (∀ addr, 4 * m ≤ addr →
        (addr < NLAOrdinaryPhaseMachine.pointBase Dg cbG ∨
          NLAOrdinaryPhaseMachine.pointBase Dg cbG +
            4 * (NLAOrdinaryPhaseMachine.sampleCount Dg + m) ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ r, 23 ≤ r → u.indices r = s.indices r) ∧ u.indices 17 = s.indices 17 ∧
      (∀ r, 27 ≤ r → u.registers r = s.registers r) ∧
      u.registers 20 = s.registers 20 ∧ u.registers 21 = s.registers 21 := by
  let v := denominatorState s n
  have hPrefix := denominator_execute s n hpc hN
  have hDataV : DataIndices m nodes cbP Dp cbQ Dq v := hData.transfer (by intros; rfl)
  obtain ⟨t, u, j, hRun, hStop, hp, ht, hj, hIndex, hScale, hNorm, hNear, hOutput, hGood,
      hMem, hI, hA, hR, hCRe, hCIm⟩ :=
    combinedProgram_in_caller denominatorPrefix [] .halt n m Dg Dp Dq cbG cbP cbQ nodes g p q ξ h
      (denominator n) v hm (denominator_bounds n hn).1 (denominator_bounds n hn).2
      hGdegree hPdegree hQdegree hh hNonzero hClear hPTop hQTop hNodeTop
      (by simp [v, denominatorState, denominatorPrefix_length]) hGBase hGCount hDataV
      (by simpa [v, denominatorState] using hRadius) (denominatorState_word s n)
      hGCoeffs hPCoeffs hQCoeffs hNodeWords
  change execute ordinaryProgram t v = some u at hRun
  change Halted ordinaryProgram u at hStop
  have hAll := NLAScalarTrialSelector.execute_trans _ 5 t s v u hPrefix hRun
  have hTrial : outputValue u = trialParameter n (phaseValue u) j := hOutput
  have hRetention := all_trials_retain_supremum n Dg hn hDg g hGdegree h hh
    (phaseValue u) hNorm hNear j hj
  refine ⟨5 + t, u, j, hAll, hStop, ?_, ?_, hj, hIndex, ?_, ?_, hNorm, hNear, hTrial, ?_, ?_,
    hMem, hI, hA, ?_, ?_, ?_⟩
  · simpa only [denominatorPrefix_length] using hp
  · exact (Nat.add_le_add_left ht 5).trans (ordinary_cost n m Dg Dp Dq hn hm hDg hDp hDq)
  · exact hScale
  · exact (hR 26 (by decide)).trans (denominatorState_word s n)
  · simpa only [hTrial] using hRetention
  · intro i hi
    have hTen : 10 * denominator n = 10000 * (n : ℝ) ^ 4 := by unfold denominator; ring
    simpa only [hTen] using hGood i hi
  · intro r hr
    simpa [v, denominatorState, Function.update_of_ne (by omega : r ≠ 26),
      Function.update_of_ne (by omega : r ≠ 14)] using hR r (by omega)
  · simpa [v, denominatorState] using hCRe
  · simpa [v, denominatorState] using hCIm

theorem ordinaryProgram_in_caller (before after : Program) (stop : Instruction)
    (n m Dg Dp Dq cbG cbP cbQ nodes : ℕ) (g p q : Polynomial ℂ) (ξ : ℕ → ℂ) (h : ℝ) (s : MachineState)
    (hn : 2 ≤ n) (hm : m ≤ n) (hDg : Dg ≤ 2 * n - 2) (hDp : Dp ≤ n) (hDq : Dq ≤ n)
    (hGdegree : g.natDegree ≤ Dg) (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hh : 0 < h) (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ cbG) (hPTop : cbP + 2 * (Dp + 1) ≤ cbG)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ cbG) (hNodeTop : nodes + 2 * m ≤ cbG)
    (hpc : s.pc = before.length) (hN : s.indices 27 = n)
    (hGBase : s.indices 15 = cbG) (hGCount : s.indices 16 = Dg + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s) (hRadius : s.registers 10 = h)
    (hGCoeffs : ∀ k ≤ Dg, s.memory (cbG + 2 * k) = (g.coeff k).re ∧
      s.memory (cbG + 2 * k + 1) = (g.coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u j, execute (embedProgram before ordinaryProgram after stop) t s = some u ∧
      (embedProgram before ordinaryProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 304 ∧ t ≤ 110000 * n ^ 2 ∧ j ≤ 2 * n ∧ u.indices 3 = j ∧
      u.registers 4 = 1 + (j : ℝ) / (1000 * (n : ℝ) ^ 4) ∧
      u.registers 26 = 1000 * (n : ℝ) ^ 4 ∧ ‖phaseValue u‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' sphere 0 h) ≤ ‖g.eval (phaseValue u)‖ ∧
      outputValue u = trialParameter n (phaseValue u) j ∧
      (9 / 10 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' sphere 0 h) ≤ ‖g.eval (outputValue u)‖ ∧
      (∀ i < m, ‖p.eval (ξ i)‖ / (10000 * (n : ℝ) ^ 4) ≤
        ‖(p - Polynomial.C (outputValue u) * q).eval (ξ i)‖) ∧
      (∀ addr, 4 * m ≤ addr →
        (addr < NLAOrdinaryPhaseMachine.pointBase Dg cbG ∨
          NLAOrdinaryPhaseMachine.pointBase Dg cbG +
            4 * (NLAOrdinaryPhaseMachine.sampleCount Dg + m) ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ r, 23 ≤ r → u.indices r = s.indices r) ∧ u.indices 17 = s.indices 17 ∧
      (∀ r, 27 ≤ r → u.registers r = s.registers r) ∧
      u.registers 20 = s.registers 20 ∧ u.registers 21 = s.registers 21 := by
  have hData0 : DataIndices m nodes cbP Dp cbQ Dq {s with pc := 0} :=
    hData.transfer (by intros; rfl)
  obtain ⟨t, u, j, he, hh', hp, ht, hj, hIndex, hScale, hDWord, hNorm, hNear, hTrial,
      hRetain, hGood, hMem, hI, hA, hR, hCRe, hCIm⟩ :=
    ordinaryProgram_correct n m Dg Dp Dq cbG cbP cbQ nodes g p q ξ h {s with pc := 0}
      hn hm hDg hDp hDq hGdegree hPdegree hQdegree hh hNonzero hClear hPTop hQTop hNodeTop
      rfl hN hGBase hGCount hData0 hRadius hGCoeffs hPCoeffs hQCoeffs hNodeWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before ordinaryProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  exact ⟨t, relocateState before.length u, j, hRun,
    embedProgram_halt_target before ordinaryProgram after stop u hh', congrArg (before.length + ·) hp,
    ht, hj, hIndex, hScale, hDWord, hNorm, hNear, hTrial, hRetain, hGood, hMem, hI, hA, hR, hCRe, hCIm⟩

end NLAOrdinaryPhaseNode

end

/-! Actual bounded root-list compactness and qualitative multiplicity-preserving matching continuity. -/

noncomputable section

namespace NLARootConfigurationContinuity

open Polynomial Filter Set
open scoped BigOperators Topology

theorem continuous_root_product_eval {m : ℕ} (z : ℂ) :
    Continuous (fun a : Fin m → ℂ => ∏ i, (z - a i)) := by
  exact continuous_finset_prod _ (fun i _ => continuous_const.sub (continuous_apply i))

/-- Bounded full root lists whose polynomial evaluations converge admit
eventually arbitrarily close bijective matchings. Repeated roots are retained.
This is a qualitative compactness lemma; it has no executable cost claim. -/
theorem eventually_matching_of_bounded_evaluation_convergence {m : ℕ}
    (a : Fin m → ℂ) (b : ℕ → Fin m → ℂ) (R : ℝ)
    (hBound : ∀ k i, ‖b k i‖ ≤ R)
    (hEval : ∀ z : ℂ, Tendsto (fun k => ∏ i, (z - b k i)) atTop
      (𝓝 (∏ i, (z - a i)))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ e : Equiv.Perm (Fin m), ∀ i, ‖b k (e i) - a i‖ < ε := by
  classical
  by_contra h
  have hBad : ∃ᶠ k in atTop,
      ¬ ∃ e : Equiv.Perm (Fin m), ∀ i, ‖b k (e i) - a i‖ < ε := by
    simpa only [Filter.Frequently, not_not] using h
  obtain ⟨ψ, hψ, hψBad⟩ := extraction_of_frequently_atTop hBad
  have hCompact : IsCompact {u : Fin m → ℂ | ∀ i, u i ∈ Metric.closedBall 0 R} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall 0 R)
  obtain ⟨u, _, φ, hφ, hLimit⟩ := hCompact.tendsto_subseq
    (x := fun k => b (ψ k)) (fun k i => by simpa using hBound (ψ k) i)
  have hFactor : (∏ i, (X - C (u i))) = ∏ i, (X - C (a i)) := by
    apply Polynomial.funext
    intro z
    have hL := (continuous_root_product_eval z).continuousAt.tendsto.comp hLimit
    have hA := ((hEval z).comp hψ.tendsto_atTop).comp hφ.tendsto_atTop
    simpa only [Function.comp_apply, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using tendsto_nhds_unique hL hA
  obtain ⟨e, he⟩ := NLARootConfiguration.equal_products_permutation a u hFactor.symm
  have hNear : ∀ i, ∀ᶠ k in atTop, ‖b (ψ (φ k)) (e i) - a i‖ < ε := by
    intro i
    have hCoordinate := (tendsto_pi_nhds.mp hLimit) (e i)
    have hDistance := (Metric.tendsto_nhds.mp hCoordinate) ε hε
    simpa only [Function.comp_apply, dist_eq_norm, he i] using hDistance
  obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr hNear).exists
  exact hψBad (φ k) ⟨e, hk⟩

end NLARootConfigurationContinuity

end

/-! Actual finite root-cluster graph, simple-path diameter and separated-label stability. -/

noncomputable section

namespace NLARootClusterGeometry

/-- Connect indexed centers at distance at most twice the enlarged cover
radius. Repeated centers remain separate indexed vertices. -/
def clusterGraph {m : ℕ} (a : Fin m → ℂ) (R : ℝ) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ dist (a i) (a j) ≤ 2 * R
  symm := ⟨by intro i j h; exact ⟨Ne.symm h.1, by simpa only [dist_comm] using h.2⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

theorem components_eq_of_close {m : ℕ} (a : Fin m → ℂ) (R : ℝ) (i j : Fin m)
    (h : dist (a i) (a j) ≤ 2 * R) :
    (clusterGraph a R).connectedComponentMk i = (clusterGraph a R).connectedComponentMk j := by
  by_cases hij : i = j
  · subst j; rfl
  · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨hij,h⟩)

theorem walk_distance_bound {V : Type*} (G : SimpleGraph V) (a : V → ℂ) (c : ℝ)
    (hEdges : ∀ i j, G.Adj i j → dist (a i) (a j) ≤ c)
    {i j : V} (p : G.Walk i j) : dist (a i) (a j) ≤ (p.length : ℝ) * c := by
  induction p with
  | nil => simp
  | @cons i k j h p ih =>
    have hTriangle := dist_triangle (a i) (a k) (a j)
    have hStep := hEdges i k h
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- The simple path has at most m-1 edges; its diameter bound therefore
retains the factor needed by the source multiplicity-matching constant. -/
theorem component_diameter {m : ℕ} (a : Fin m → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (i j : Fin m)
    (h : (clusterGraph a R).connectedComponentMk i =
      (clusterGraph a R).connectedComponentMk j) :
    dist (a i) (a j) ≤ (m - 1 : ℕ) * (2 * R) := by
  apply (SimpleGraph.ConnectedComponent.exact h).elim_path
  intro p
  have hLength : p.val.length ≤ m - 1 := by
    have hp := p.isPath.length_lt
    simp only [Fintype.card_fin] at hp
    omega
  have hDistance := walk_distance_bound (clusterGraph a R) a (2 * R)
    (fun i j h => h.2) p.val
  exact hDistance.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLength) (by positivity))

/-- Close covered points necessarily have their centers in the same cluster. -/
theorem close_points_same_component {m : ℕ} (a : Fin m → ℂ) (R ρ : ℝ)
    (z w : ℂ) (i j : Fin m) (hz : dist z (a i) ≤ ρ) (hw : dist w (a j) ≤ ρ)
    (hzw : dist z w < 2 * (R - ρ)) :
    (clusterGraph a R).connectedComponentMk i = (clusterGraph a R).connectedComponentMk j := by
  apply components_eq_of_close
  have h1 := dist_triangle (a i) z (a j)
  have h2 := dist_triangle z w (a j)
  rw [dist_comm (a i) z] at h1
  linarith

theorem points_in_same_component_distance {m : ℕ} (hm : 0 < m)
    (a : Fin m → ℂ) (R ρ : ℝ) (hR : 0 ≤ R) (hρR : ρ ≤ R)
    (z w : ℂ) (i j : Fin m) (hz : dist z (a i) ≤ ρ) (hw : dist w (a j) ≤ ρ)
    (h : (clusterGraph a R).connectedComponentMk i =
      (clusterGraph a R).connectedComponentMk j) :
    dist z w ≤ 2 * (m : ℝ) * R := by
  have hDiameter := component_diameter a R hR i j h
  have h1 := dist_triangle z (a i) w
  have h2 := dist_triangle (a i) (a j) w
  rw [dist_comm (a j) w] at h2
  have hCast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hCast] at hDiameter
  nlinarith

end NLARootClusterGeometry

end

/-! Actual homotopy root multiplicity counts are continuous and constant across separated clusters. -/

noncomputable section

namespace NLARootClusterCounts

open NLARootClusterGeometry NLARootConfigurationContinuity Filter
open scoped BigOperators Topology Classical

theorem fiber_card_eq_of_permutation {I C : Type*} [Fintype I]
    (f g : I → C) (e : Equiv.Perm I) (h : ∀ i, g (e i) = f i) (c : C) :
    Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
  classical
  exact Fintype.card_congr (e.subtypeEquiv (fun i => by rw [h i]))

/-- Counts retain the indexed multiplicity, even when root values coincide. -/
def clusterCount {m : ℕ} (a : Fin m → ℂ) (R : ℝ) (label : Fin m → Fin m)
    (C : (clusterGraph a R).ConnectedComponent) : ℕ :=
  Fintype.card {i // (clusterGraph a R).connectedComponentMk (label i) = C}

theorem cluster_count_continuous {T : Type*} [TopologicalSpace T] [SequentialSpace T]
    {m : ℕ} (a : Fin m → ℂ) (R ρ M : ℝ) (hρR : ρ < R)
    (roots : T → Fin m → ℂ) (label : T → Fin m → Fin m)
    (hCover : ∀ t i, dist (roots t i) (a (label t i)) ≤ ρ)
    (hBound : ∀ t i, ‖roots t i‖ ≤ M)
    (hEval : ∀ z : ℂ, Continuous (fun t => ∏ i, (z - roots t i)))
    (C : (clusterGraph a R).ConnectedComponent) :
    Continuous (fun t => clusterCount a R (label t) C) := by
  classical
  apply SeqContinuous.continuous
  intro u t hu
  have hε : 0 < 2 * (R - ρ) := by linarith
  have hMatching := eventually_matching_of_bounded_evaluation_convergence
    (roots t) (fun k => roots (u k)) M (fun k i => hBound (u k) i)
    (fun z => (hEval z).continuousAt.tendsto.comp hu) (2 * (R - ρ)) hε
  have hCounts : ∀ᶠ k in atTop, clusterCount a R (label (u k)) C = clusterCount a R (label t) C := by
    filter_upwards [hMatching] with k hk
    obtain ⟨e, he⟩ := hk
    apply Eq.symm
    apply fiber_card_eq_of_permutation _ _ e
    intro i
    exact close_points_same_component a R ρ (roots (u k) (e i)) (roots t i)
      (label (u k) (e i)) (label t i) (hCover (u k) (e i)) (hCover t i)
      (by simpa only [dist_eq_norm] using he i)
  exact tendsto_const_nhds.congr' (hCounts.mono (fun _ h => h.symm))

/-- A continuous polynomial homotopy cannot move indexed root multiplicity
between separated clusters. The lists themselves need not be continuous. -/
theorem cluster_count_constant {T : Type*} [TopologicalSpace T] [SequentialSpace T]
    [PreconnectedSpace T] {m : ℕ} (a : Fin m → ℂ) (R ρ M : ℝ) (hρR : ρ < R)
    (roots : T → Fin m → ℂ) (label : T → Fin m → Fin m)
    (hCover : ∀ t i, dist (roots t i) (a (label t i)) ≤ ρ)
    (hBound : ∀ t i, ‖roots t i‖ ≤ M)
    (hEval : ∀ z : ℂ, Continuous (fun t => ∏ i, (z - roots t i)))
    (C : (clusterGraph a R).ConnectedComponent) (t s : T) :
    clusterCount a R (label t) C = clusterCount a R (label s) C := by
  exact PreconnectedSpace.constant inferInstance
    (cluster_count_continuous a R ρ M hρR roots label hCover hBound hEval C)

end NLARootClusterCounts

end

/-! Actual quantitative bijective root matching and zero-safe finite-permutation radius limit. -/

noncomputable section

namespace NLARootFamilyMatching

open NLARootClusterGeometry NLARootClusterCounts
open scoped Classical BigOperators Topology

theorem matching_enlarged_cover_radius {T : Type*} [TopologicalSpace T] [SequentialSpace T]
    [PreconnectedSpace T] {m : ℕ} (hm : 0 < m) (a : Fin m → ℂ)
    (R ρ M : ℝ) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (roots : T → Fin m → ℂ)
    (hCover : ∀ t i, ∃ j, dist (roots t i) (a j) ≤ ρ)
    (hBound : ∀ t i, ‖roots t i‖ ≤ M)
    (hEval : ∀ z : ℂ, Continuous (fun t => ∏ i, (z - roots t i))) (s t : T) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, dist (roots s i) (roots t (e i)) ≤ 2 * (m : ℝ) * R := by
  let label : T → Fin m → Fin m := fun u i => Classical.choose (hCover u i)
  have hLabel (u : T) (i : Fin m) : dist (roots u i) (a (label u i)) ≤ ρ :=
    Classical.choose_spec (hCover u i)
  let G := clusterGraph a R
  let f : Fin m → G.ConnectedComponent := fun i => G.connectedComponentMk (label s i)
  let g : Fin m → G.ConnectedComponent := fun i => G.connectedComponentMk (label t i)
  have hCard (C : G.ConnectedComponent) :
      Fintype.card {i // f i = C} = Fintype.card {i // g i = C} :=
    cluster_count_constant a R ρ M hρR roots label hLabel hBound hEval C s t
  let fiber : ∀ C, {i // f i = C} ≃ {i // g i = C} :=
    fun C => Fintype.equivOfCardEq (hCard C)
  let e := Equiv.ofFiberEquiv fiber
  refine ⟨e, fun i => ?_⟩
  have hSame : G.connectedComponentMk (label s i) = G.connectedComponentMk (label t (e i)) :=
    (Equiv.ofFiberEquiv_map fiber i).symm
  exact points_in_same_component_distance hm a R ρ (hρ.trans hρR.le) hρR.le
    (roots s i) (roots t (e i)) (label s i) (label t (e i)) (hLabel s i) (hLabel t (e i)) hSame

/-- The enlarged radius is removed by minimizing over the finite set of
permutations. This includes radius zero; no limiting permutation is assumed. -/
theorem matching_cover_radius {T : Type*} [TopologicalSpace T] [SequentialSpace T]
    [PreconnectedSpace T] {m : ℕ} (hm : 0 < m) (a : Fin m → ℂ)
    (ρ M : ℝ) (hρ : 0 ≤ ρ) (roots : T → Fin m → ℂ)
    (hCover : ∀ t i, ∃ j, dist (roots t i) (a j) ≤ ρ)
    (hBound : ∀ t i, ‖roots t i‖ ≤ M)
    (hEval : ∀ z : ℂ, Continuous (fun t => ∏ i, (z - roots t i))) (s t : T) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, dist (roots s i) (roots t (e i)) ≤ 2 * (m : ℝ) * ρ := by
  let cost : Equiv.Perm (Fin m) → ℝ := fun e => ‖fun i => roots s i - roots t (e i)‖
  obtain ⟨e, _, hMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin m)))
    cost Finset.univ_nonempty
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hCost : cost e ≤ 2 * (m : ℝ) * ρ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let R := ρ + ε / (2 * (m : ℝ))
    have hρR : ρ < R := by
      dsimp [R]
      exact lt_add_of_pos_right ρ (div_pos hε (by positivity))
    obtain ⟨f, hf⟩ := matching_enlarged_cover_radius hm a R ρ M hρ hρR roots hCover hBound hEval s t
    have hF : cost f ≤ 2 * (m : ℝ) * R := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      simpa only [dist_eq_norm] using hf i
    have hAlgebra : 2 * (m : ℝ) * R = 2 * (m : ℝ) * ρ + ε := by
      dsimp [R]
      field_simp [ne_of_gt hmR]
      <;> ring
    exact ((hMin f (Finset.mem_univ _)).trans hF).trans_eq hAlgebra
  refine ⟨e, fun i => ?_⟩
  have hI : dist (roots s i) (roots t (e i)) ≤ cost e := by
    simpa only [dist_eq_norm] using norm_le_pi_norm (fun i => roots s i - roots t (e i)) i
  exact hI.trans hCost

end NLARootFamilyMatching

end

/-! Full source coefficient residual to root matching with multiplicities and the exact four-m radius constant. -/

noncomputable section

namespace NLACoefficientRootMatching

open Polynomial NLARootResidualCover NLARootConfiguration NLARootFamilyMatching
open scoped Classical BigOperators Topology

theorem homotopy_monic_degree {m : ℕ} (p q : Polynomial ℂ)
    (hp : p.Monic) (hq : q.Monic) (hpDegree : p.natDegree = m) (hqDegree : q.natDegree = m)
    (t : ℝ) : (homotopyPolynomial p q t).Monic ∧ (homotopyPolynomial p q t).natDegree = m := by
  have hResidual : (q - p).natDegree ≤ m :=
    (Polynomial.natDegree_sub_le q p).trans (by simp only [hpDegree,hqDegree,max_self]; exact Nat.le_refl m)
  have hMul : (C (t : ℂ) * (q - p)).natDegree ≤ m :=
    (Polynomial.natDegree_mul_le (p := C (t : ℂ)) (q := q - p)).trans
      (by simpa only [Polynomial.natDegree_C,zero_add] using hResidual)
  have hDegree : (homotopyPolynomial p q t).natDegree ≤ m :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hpDegree.le hMul)
  have hpTop : p.coeff m = 1 := by simpa only [Polynomial.leadingCoeff,hpDegree] using hp.leadingCoeff
  have hqTop : q.coeff m = 1 := by simpa only [Polynomial.leadingCoeff,hqDegree] using hq.leadingCoeff
  have hTop : (homotopyPolynomial p q t).coeff m = 1 := by
    simp only [homotopyPolynomial,Polynomial.coeff_add,Polynomial.coeff_C_mul,
      Polynomial.coeff_sub,hpTop,hqTop,sub_self,mul_zero,add_zero]
  have hExact : (homotopyPolynomial p q t).natDegree = m :=
    hDegree.antisymm (Polynomial.le_natDegree_of_ne_zero (by rw [hTop]; norm_num))
  refine ⟨?_,hExact⟩
  change (homotopyPolynomial p q t).leadingCoeff = 1
  simpa only [Polynomial.leadingCoeff,hExact] using hTop

/-- Full source Lemma3.4 for any two indexed full root factorizations.
Repetitions and zero residual are included; no matching, motion or component
count certificate is supplied as an input. -/
theorem coefficient_error_matching {m : ℕ} (hm : 0 < m) (p q : Polynomial ℂ)
    (hp : p.Monic) (hq : q.Monic) (hpDegree : p.natDegree = m) (hqDegree : q.natDegree = m)
    (a b : Fin m → ℂ)
    (hA : p = ∏ i, (X - C (a i))) (hB : q = ∏ i, (X - C (b i)))
    (hUnit : ∀ i, ‖a i‖ ≤ 1) (e : ℝ)
    (hResidual : coefficientNorm (q - p) ≤ e) (hSmall : e < ((2 : ℝ) ^ m)⁻¹) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, ‖a i - b (σ i)‖ ≤ 4 * (m : ℝ) * e ^ ((m : ℝ)⁻¹) := by
  let T := Set.Icc (0 : ℝ) 1
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Icc
  let t0 : T := ⟨0,by constructor <;> norm_num⟩
  let t1 : T := ⟨1,by constructor <;> norm_num⟩
  have hExists (t : T) : ∃ r : Fin m → ℂ,
      homotopyPolynomial p q t.val = ∏ i, (X - C (r i)) :=
    exists_monic_root_factorization _ (homotopy_monic_degree p q hp hq hpDegree hqDegree t.val).1
      (homotopy_monic_degree p q hp hq hpDegree hqDegree t.val).2
  let roots : T → Fin m → ℂ := fun t => Classical.choose (hExists t)
  have hFactor (t : T) : homotopyPolynomial p q t.val = ∏ i, (X - C (roots t i)) :=
    Classical.choose_spec (hExists t)
  have hRoot (t : T) (i : Fin m) : (homotopyPolynomial p q t.val).eval (roots t i) = 0 := by
    rw [hFactor t,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hResidualDegree : (q - p).natDegree ≤ m :=
    (Polynomial.natDegree_sub_le q p).trans (by simp only [hpDegree,hqDegree,max_self]; exact Nat.le_refl m)
  let ρ := 2 * e ^ ((m : ℝ)⁻¹)
  have he : 0 ≤ e := (coefficientNorm_nonneg _).trans hResidual
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hCover (t : T) (i : Fin m) : ∃ j, dist (roots t i) (a j) ≤ ρ := by
    simpa only [dist_eq_norm] using homotopy_root_cover_source_radius hm p q a hA hUnit
      hResidualDegree e hResidual hSmall t.val t.property.1 t.property.2 (roots t i) (hRoot t i)
  have hBound (t : T) (i : Fin m) : ‖roots t i‖ ≤ 2 :=
    (homotopy_root_norm_lt_two p q a hA hUnit hResidualDegree e hResidual hSmall
      t.val t.property.1 t.property.2 (roots t i) (hRoot t i)).le
  have hEval (z : ℂ) : Continuous (fun t : T => ∏ i, (z - roots t i)) := by
    have hEq : (fun t : T => ∏ i, (z - roots t i)) =
        (fun t : T => (homotopyPolynomial p q t.val).eval z) := by
      funext t
      rw [hFactor t,Polynomial.eval_prod]
      simp
    rw [hEq]
    simp only [homotopyPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  obtain ⟨σ, hσ⟩ := matching_cover_radius hm a ρ 2 hρ roots hCover hBound hEval t0 t1
  have hP0 : p = ∏ i, (X - C (roots t0 i)) := by
    simpa only [t0,homotopyPolynomial,Complex.ofReal_zero,map_zero,zero_mul,add_zero] using hFactor t0
  have hQ1 : q = ∏ i, (X - C (roots t1 i)) := by
    simpa only [t1,homotopyPolynomial,Complex.ofReal_one,map_one,one_mul,
      ← add_sub_assoc,add_sub_cancel_left] using hFactor t1
  obtain ⟨α,hα⟩ := equal_products_permutation a (roots t0) (hA.symm.trans hP0)
  obtain ⟨β,hβ⟩ := equal_products_permutation (roots t1) b (hQ1.symm.trans hB)
  refine ⟨α.trans (σ.trans β),fun i => ?_⟩
  have h := hσ (α i)
  rw [hα i,← hβ (σ (α i))] at h
  simpa only [Equiv.trans_apply,dist_eq_norm,ρ,show 2 * (m : ℝ) * (2 * e ^ ((m : ℝ)⁻¹)) =
    4 * (m : ℝ) * e ^ ((m : ℝ)⁻¹) by ring] using h

theorem exists_matched_root_factorizations {m : ℕ} (hm : 0 < m) (p q : Polynomial ℂ)
    (hp : p.Monic) (hq : q.Monic) (hpDegree : p.natDegree = m) (hqDegree : q.natDegree = m)
    (hUnit : ∀ z ∈ p.roots, ‖z‖ ≤ 1) (e : ℝ)
    (hResidual : coefficientNorm (q - p) ≤ e) (hSmall : e < ((2 : ℝ) ^ m)⁻¹) :
    ∃ a b : Fin m → ℂ, p = ∏ i, (X - C (a i)) ∧ q = ∏ i, (X - C (b i)) ∧
      ∀ i, ‖a i - b i‖ ≤ 4 * (m : ℝ) * e ^ ((m : ℝ)⁻¹) := by
  obtain ⟨a,hA⟩ := exists_monic_root_factorization p hp hpDegree
  obtain ⟨b,hB⟩ := exists_monic_root_factorization q hq hqDegree
  have hUnitA (i : Fin m) : ‖a i‖ ≤ 1 := by
    apply hUnit
    apply (Polynomial.mem_roots hp.ne_zero).mpr
    change p.eval (a i) = 0
    rw [hA,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨σ,hσ⟩ := coefficient_error_matching hm p q hp hq hpDegree hqDegree a b hA hB hUnitA
    e hResidual hSmall
  refine ⟨a,b ∘ σ,hA,?_,hσ⟩
  rw [hB]
  exact (Equiv.prod_comp (σ : Fin m ≃ Fin m) (fun i => X - C (b i))).symm

end NLACoefficientRootMatching

end

/-! Kernel-checked Graeffe precision and radius enclosure numerical margins; no hull algorithm claim. -/

noncomputable section

namespace NLARootRadiusNumerics

noncomputable def relativeRadiusError (m : ℕ) : ℝ := (2 ^ 35 * (m : ℝ) ^ 2)⁻¹

theorem relative_error_positive_small {m : ℕ} (hm : 2 ≤ m) :
    0 < relativeRadiusError m ∧ relativeRadiusError m ≤ 1 / 2 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hDen : (2 : ℝ) ≤ 2 ^ 35 * (m : ℝ) ^ 2 := by nlinarith
  constructor
  · unfold relativeRadiusError; positivity
  · simpa only [relativeRadiusError,one_div] using
      (inv_le_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr hDen

theorem logarithmic_width_bound (m : ℕ) :
    (m : ℝ) * Real.log 2 + Real.log ((m : ℝ) + 1) ≤ 2 * m * Real.log 2 := by
  have hPow : m + 1 ≤ 2 ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      omega
  have hPowR : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hPow
  have hLog := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) + 1) hPowR
  rw [Real.log_pow] at hLog
  linarith

theorem graeffe_log_error_bound {m N : ℕ} (hm : 2 ≤ m) (hN : 2 ^ 38 * m ^ 3 ≤ N) :
    (2 * (m : ℝ) * Real.log 2) / N ≤ relativeRadiusError m / 4 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hNR : (2 : ℝ) ^ 38 * (m : ℝ) ^ 3 ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hLog : Real.log (2 : ℝ) < 1 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    norm_num at h
    exact h
  apply (div_le_iff₀ hNp).mpr
  have hD : 0 < (2 : ℝ) ^ 35 * (m : ℝ) ^ 2 := by positivity
  have hId : (relativeRadiusError m / 4) * ((2 : ℝ) ^ 38 * (m : ℝ) ^ 3) = 2 * m := by
    unfold relativeRadiusError
    field_simp
    <;> ring
  have hMul := mul_le_mul_of_nonneg_left hNR (by unfold relativeRadiusError; positivity : 0 ≤ relativeRadiusError m / 4)
  rw [hId] at hMul
  nlinarith

theorem graeffe_radius_multiplier {m N : ℕ} (hm : 2 ≤ m) (hN : 2 ^ 38 * m ^ 3 ≤ N) :
    Real.exp (((m : ℝ) * Real.log 2 + Real.log ((m : ℝ) + 1)) / N) <
      1 + relativeRadiusError m := by
  let ρ := relativeRadiusError m
  have hρ := relative_error_positive_small hm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hNR : (2 : ℝ) ^ 38 * (m : ℝ) ^ 3 ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNR
  have hLog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hx0 : 0 < (2 * (m : ℝ) * Real.log 2) / N := by positivity
  have hx := graeffe_log_error_bound hm hN
  have hx1 : (2 * (m : ℝ) * Real.log 2) / N < 1 := by linarith [hρ.2]
  have hExp := Real.exp_bound_div_one_sub_of_interval' hx0 hx1
  have hRational : 1 / (1 - (2 * (m : ℝ) * Real.log 2) / N) < 1 + ρ := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 - (2 * (m : ℝ) * Real.log 2) / N)).mpr
    have hProduct := mul_le_mul_of_nonneg_right hx (show 0 ≤ ρ by exact hρ.1.le)
    change (2 * (m : ℝ) * Real.log 2) / N * ρ ≤ ρ / 4 * ρ at hProduct
    nlinarith [hρ.1,hρ.2]
  apply (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (logarithmic_width_bound m) hNp.le)).trans_lt
  exact hExp.le.trans_lt hRational

theorem enclosure_width_margin {m : ℕ} (hm : 2 ≤ m) :
    (1 + relativeRadiusError m) ^ 2 * (1 + relativeRadiusError m / 4) ≤
      1 + 4 * relativeRadiusError m := by
  have h := relative_error_positive_small hm
  have hSquare : relativeRadiusError m ^ 2 ≤ relativeRadiusError m / 2 := by nlinarith
  have hCube : relativeRadiusError m ^ 3 ≤ relativeRadiusError m / 4 := by
    have hMul := mul_le_mul_of_nonneg_right hSquare h.1.le
    nlinarith
  nlinarith

end NLARootRadiusNumerics

end

/-! Actual Cauchy matrix invertibility from distinct disjoint nodes including empty dimension. -/

noncomputable section

namespace NLACauchyInvertibility

open Polynomial Matrix
open scoped BigOperators Classical

def cauchyMatrix {n : ℕ} (a b : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (a i - b j)⁻¹

def deletedFactor {n : ℕ} (b : Fin n → ℂ) (j : Fin n) : Polynomial ℂ :=
  ∏ k ∈ (Finset.univ : Finset (Fin n)).erase j, (X - C (b k))

def kernelNumerator {n : ℕ} (b x : Fin n → ℂ) : Polynomial ℂ :=
  ∑ j, C (x j) * deletedFactor b j

theorem deletedFactor_natDegree {n : ℕ} (b : Fin n → ℂ) (j : Fin n) :
    (deletedFactor b j).natDegree = n - 1 := by
  unfold deletedFactor
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C (b k))]
  simp

theorem kernelNumerator_natDegree {n : ℕ} (b x : Fin n → ℂ) :
    (kernelNumerator b x).natDegree ≤ n - 1 := by
  unfold kernelNumerator
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_mul_le (p := C (x j)) (q := deletedFactor b j)).trans
    (by simp only [Polynomial.natDegree_C,zero_add,deletedFactor_natDegree]; exact Nat.le_refl _)

theorem deletedFactor_eval_other {n : ℕ} (b : Fin n → ℂ) (j k : Fin n) (hjk : j ≠ k) :
    (deletedFactor b k).eval (b j) = 0 := by
  rw [deletedFactor,Polynomial.eval_prod]
  exact Finset.prod_eq_zero (i := j)
    (Finset.mem_erase.mpr ⟨hjk,Finset.mem_univ _⟩) (by simp)

theorem kernelNumerator_eval_node {n : ℕ} (b x : Fin n → ℂ) (j : Fin n) :
    (kernelNumerator b x).eval (b j) = x j * ∏ k ∈ (Finset.univ : Finset (Fin n)).erase j, (b j - b k) := by
  rw [kernelNumerator,Polynomial.eval_finsetSum,Finset.sum_eq_single j]
  · simp only [Polynomial.eval_mul,Polynomial.eval_C,deletedFactor,Polynomial.eval_prod,
      Polynomial.eval_sub,Polynomial.eval_X]
  · intro k _ hkj
    rw [Polynomial.eval_mul,deletedFactor_eval_other b j k (Ne.symm hkj),mul_zero]
  · simp

theorem kernelNumerator_eval_away {n : ℕ} (b x : Fin n → ℂ) (z : ℂ)
    (hAway : ∀ j, z ≠ b j) :
    (kernelNumerator b x).eval z = (∏ k, (z - b k)) * ∑ j, (z - b j)⁻¹ * x j := by
  rw [kernelNumerator,Polynomial.eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hProduct := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
    (fun k => z - b k) (Finset.mem_univ j)
  simp only [Polynomial.eval_mul,Polynomial.eval_C,deletedFactor,Polynomial.eval_prod,
    Polynomial.eval_sub,Polynomial.eval_X]
  rw [← hProduct]
  field_simp [sub_ne_zero.mpr (hAway j)]
  <;> ring

theorem cauchy_kernel_trivial {n : ℕ} (a b : Fin n → ℂ)
    (ha : Function.Injective a) (hb : Function.Injective b) (hApart : ∀ i j, a i ≠ b j)
    (x : Fin n → ℂ) (hKernel : cauchyMatrix a b *ᵥ x = 0) : x = 0 := by
  by_cases hn : n = 0
  · subst n
    ext i
    exact Fin.elim0 i
  have hZero : kernelNumerator b x = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ha
    · intro i
      rw [kernelNumerator_eval_away b x (a i) (hApart i)]
      have hi := congrFun hKernel i
      change (∑ j, (a i - b j)⁻¹ * x j) = 0 at hi
      rw [hi,mul_zero]
    · simpa only [Fintype.card_fin] using (kernelNumerator_natDegree b x).trans_lt
        (show n - 1 < n by omega)
  ext j
  have hValue : x j * ∏ k ∈ (Finset.univ : Finset (Fin n)).erase j, (b j - b k) = 0 := by
    rw [← kernelNumerator_eval_node, hZero, Polynomial.eval_zero]
  have hProduct : (∏ k ∈ (Finset.univ : Finset (Fin n)).erase j, (b j - b k)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hb he).symm)
  exact (mul_eq_zero.mp hValue).resolve_right hProduct

/-- Actual Cauchy invertibility, including the empty matrix. This is a
mathematical theorem and makes no inversion-program or fast-cost claim. -/
theorem cauchy_isUnit {n : ℕ} (a b : Fin n → ℂ)
    (ha : Function.Injective a) (hb : Function.Injective b) (hApart : ∀ i j, a i ≠ b j) :
    IsUnit (cauchyMatrix a b) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  have hKernel : cauchyMatrix a b *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub,hxy,sub_self]
  exact sub_eq_zero.mp (cauchy_kernel_trivial a b ha hb hApart (x - y) hKernel)

end NLACauchyInvertibility

end

/-! Actual source real auxiliary Cauchy nodes are injective and yield invertible matrices against bounded spectra and queries. -/

noncomputable section

namespace NLAAuxiliaryCauchyNodes

open NLACauchyInvertibility

/-- The source real auxiliary list, represented as complex field values. -/
def shiftedNodes {n : ℕ} (offset : ℝ) (i : Fin n) : ℂ :=
  ((offset + (i.val : ℝ) / (n : ℝ) : ℝ) : ℂ)

theorem shiftedNodes_injective {n : ℕ} (offset : ℝ) :
    Function.Injective (shiftedNodes (n := n) offset) := by
  intro i j h
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := i.isLt; omega)
  have hReal : offset + (i.val : ℝ) / (n : ℝ) = offset + (j.val : ℝ) / (n : ℝ) :=
    Complex.ofReal_injective h
  have hDivide := add_left_cancel hReal
  have hValues := (div_left_inj' hn).mp hDivide
  apply Fin.ext
  exact_mod_cast hValues

theorem shiftedNodes_norm_lower {n : ℕ} (offset : ℝ) (hOffset : 0 ≤ offset) (i : Fin n) :
    offset ≤ ‖shiftedNodes offset i‖ := by
  have hRatio : 0 ≤ (i.val : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [shiftedNodes,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg hOffset hRatio)]
  exact le_add_of_nonneg_right hRatio

theorem shiftedNodes_apart_of_norm_bound {n : ℕ} (offset M : ℝ) (hOffset : 0 ≤ offset)
    (hGap : M < offset) (z : ℂ) (hz : ‖z‖ ≤ M) (i : Fin n) : shiftedNodes offset i ≠ z := by
  intro h
  have hLower := shiftedNodes_norm_lower offset hOffset i
  rw [h] at hLower
  linarith

/-- The actual left auxiliary matrix is invertible from the reference spectrum
hypotheses alone. No auxiliary inverse is supplied. -/
theorem reference_auxiliary_isUnit {n : ℕ} (eigenvals : Fin n → ℂ)
    (hInjective : Function.Injective eigenvals) (hNorm : ∀ j, ‖eigenvals j‖ ≤ 2) :
    IsUnit (cauchyMatrix (shiftedNodes (n := n) 8) eigenvals) := by
  exact cauchy_isUnit _ _ (shiftedNodes_injective 8) hInjective
    (fun i j => shiftedNodes_apart_of_norm_bound 8 2 (by norm_num) (by norm_num) _ (hNorm j) i)

/-- The actual right auxiliary matrix is invertible for distinct bounded query
nodes. Degree zero is included, as in the general Cauchy theorem. -/
theorem query_auxiliary_isUnit {n : ℕ} (queries : Fin n → ℂ)
    (hInjective : Function.Injective queries) (hNorm : ∀ i, ‖queries i‖ ≤ 3) :
    IsUnit (cauchyMatrix queries (shiftedNodes (n := n) 12)) := by
  exact cauchy_isUnit _ _ hInjective (shiftedNodes_injective 12)
    (fun i j => Ne.symm (shiftedNodes_apart_of_norm_bound 12 3 (by norm_num) (by norm_num) _ (hNorm i) j))

end NLAAuxiliaryCauchyNodes

end

/-! Actual fixed56-entry polynomial coefficient convolution with exact product words, frames and quadratic cost. -/

noncomputable section

namespace NLAPolynomialCoefficientProduct

open Polynomial DeterministicSpectralRegularisation
open scoped BigOperators Classical

/-- The exact polynomial represented by an ascending finite coefficient table. -/
def tablePolynomial (c : ℕ → ℂ) (K : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range K, Polynomial.monomial i (c i)

theorem tablePolynomial_zero (c : ℕ → ℂ) : tablePolynomial c 0 = 0 := by simp [tablePolynomial]

theorem tablePolynomial_succ (c : ℕ → ℂ) (K : ℕ) :
    tablePolynomial c (K + 1) = tablePolynomial c K + Polynomial.monomial K (c K) := by
  simp [tablePolynomial, Finset.sum_range_succ]

theorem tablePolynomial_natDegree (c : ℕ → ℂ) (K : ℕ) :
    (tablePolynomial c K).natDegree ≤ K - 1 := by
  unfold tablePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hi; omega)

theorem tablePolynomial_coefficients (p : Polynomial ℂ) (K : ℕ) (hK : p.natDegree < K) :
    tablePolynomial p.coeff K = p := by
  apply Polynomial.funext
  intro z
  simp only [tablePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact (Polynomial.eval_eq_sum_range' hK z).symm

/-- The exact polynomial after all preceding rows and j entries of row i. -/
def partialProduct (c d : ℕ → ℂ) (L i j : ℕ) : Polynomial ℂ :=
  tablePolynomial c i * tablePolynomial d L + Polynomial.monomial i (c i) * tablePolynomial d j

theorem partialProduct_initial (c d : ℕ → ℂ) (L : ℕ) : partialProduct c d L 0 0 = 0 := by
  simp [partialProduct, tablePolynomial_zero]

theorem partialProduct_next (c d : ℕ → ℂ) (L i j : ℕ) :
    partialProduct c d L i (j + 1) =
      partialProduct c d L i j + Polynomial.monomial (i + j) (c i * d j) := by
  simp only [partialProduct, tablePolynomial_succ, mul_add, Polynomial.monomial_mul_monomial]
  ring

theorem partialProduct_next_row (c d : ℕ → ℂ) (L i : ℕ) :
    partialProduct c d L i L = partialProduct c d L (i + 1) 0 := by
  simp only [partialProduct, tablePolynomial_succ, tablePolynomial_zero, mul_zero, add_zero]
  ring

theorem partialProduct_at_start (c d : ℕ → ℂ) (L i : ℕ) :
    partialProduct c d L i 0 = tablePolynomial c i * tablePolynomial d L := by
  simp [partialProduct, tablePolynomial_zero]

def productCount (K L : ℕ) : ℕ := if K = 0 ∨ L = 0 then 0 else K + L - 1

def readComplexWord (memory : ℕ → ℝ) (base k : ℕ) : ℂ :=
  ⟨memory (base + 2 * k), memory (base + 2 * k + 1)⟩

def writeComplexWord (memory : ℕ → ℝ) (address : ℕ) (v : ℂ) : ℕ → ℝ :=
  Function.update (Function.update memory address v.re) (address + 1) v.im

theorem readComplexWord_write_same (memory : ℕ → ℝ) (base k : ℕ) (v : ℂ) :
    readComplexWord (writeComplexWord memory (base + 2 * k) v) base k = v := by
  apply Complex.ext <;> simp [readComplexWord, writeComplexWord]

theorem readComplexWord_write_other (memory : ℕ → ℝ) (base i k : ℕ) (v : ℂ) (hik : k ≠ i) :
    readComplexWord (writeComplexWord memory (base + 2 * i) v) base k =
      readComplexWord memory base k := by
  have h00 : base + 2 * k ≠ base + 2 * i := by omega
  have h01 : base + 2 * k ≠ base + 2 * i + 1 := by omega
  have h10 : base + 2 * k + 1 ≠ base + 2 * i := by omega
  have h11 : base + 2 * k + 1 ≠ base + 2 * i + 1 := by omega
  simp only [readComplexWord, writeComplexWord, Function.update_of_ne h00,
    Function.update_of_ne h01, Function.update_of_ne h10, Function.update_of_ne h11]

theorem writeComplexWord_other (memory : ℕ → ℝ) (address a : ℕ) (v : ℂ)
    (h0 : a ≠ address) (h1 : a ≠ address + 1) : writeComplexWord memory address v a = memory a := by
  simp only [writeComplexWord, Function.update_of_ne h1, Function.update_of_ne h0]

/-- Fixed56-entry schoolbook convolution. Metadata: Gbase18/count19,
Tbase15/count16, resultbase20. Outputs active resultbase15/count16. -/
def productProgram : Program := [
  .indexLiteral 9 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 8 2 3,
  .indexAdd 0 19 9 4,
  .indexAdd 1 16 9 5,
  .indexLiteral 10 0 6,
  .indexBranchLT 9 0 7 53,
  .indexBranchLT 9 1 8 53,
  .indexAdd 10 0 1 9,
  .indexSub 10 10 2 10,
  .indexMul 13 10 8 11,
  .indexLiteral 14 0 12,
  .indexAdd 5 20 9 13,
  .literal 7 0 14,
  .indexBranchLT 14 13 15 18,
  .write 5 7 16,
  .indexAdd 5 5 2 17,
  .indexAdd 14 14 2 14,
  .indexLiteral 6 0 19,
  .indexAdd 3 18 9 20,
  .indexAdd 11 20 9 21,
  .indexBranchLT 6 0 22 53,
  .read 8 3 23,
  .indexAdd 3 3 2 24,
  .read 9 3 25,
  .indexAdd 3 3 2 26,
  .indexLiteral 7 0 27,
  .indexAdd 4 15 9 28,
  .indexAdd 5 11 9 29,
  .indexBranchLT 7 1 30 51,
  .read 0 4 31,
  .indexAdd 4 4 2 32,
  .read 1 4 33,
  .indexAdd 4 4 2 34,
  .read 2 5 35,
  .indexAdd 5 5 2 36,
  .read 3 5 37,
  .indexSub 5 5 2 38,
  .mul 4 8 0 39,
  .mul 5 9 1 40,
  .sub 4 4 5 41,
  .mul 5 8 1 42,
  .mul 6 9 0 43,
  .add 5 5 6 44,
  .add 2 2 4 45,
  .add 3 3 5 46,
  .write 5 2 47,
  .indexAdd 5 5 2 48,
  .write 5 3 49,
  .indexAdd 5 5 2 50,
  .indexAdd 7 7 2 29,
  .indexAdd 11 11 8 52,
  .indexAdd 6 6 2 21,
  .indexAdd 15 20 9 54,
  .indexAdd 16 10 9 55,
  .halt]

theorem productProgram_length : productProgram.length = 56 := by decide

def loadedT (s : MachineState) (v : ℂ) : MachineState :=
  {s with
    pc := 34
    registers := Function.update (Function.update s.registers 0 v.re) 1 v.im
    indices := Function.update s.indices 4 (s.indices 4 + 2)}

def loadedOldProduct (s : MachineState) (v : ℂ) : MachineState :=
  {s with
    pc := 38
    registers := Function.update (Function.update s.registers 2 v.re) 3 v.im}

def multipliedPair (s : MachineState) : MachineState :=
  {s with
    pc := 44
    registers := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.registers 4 (s.registers 8 * s.registers 0))
        5 (s.registers 9 * s.registers 1))
      4 (s.registers 8 * s.registers 0 - s.registers 9 * s.registers 1))
      5 (s.registers 8 * s.registers 1))
      6 (s.registers 9 * s.registers 0))
      5 (s.registers 8 * s.registers 1 + s.registers 9 * s.registers 0)}

def addedPair (s : MachineState) : MachineState :=
  {s with
    pc := 46
    registers := Function.update (Function.update s.registers 2 (s.registers 2 + s.registers 4))
      3 (s.registers 3 + s.registers 5)}

def storedPair (s : MachineState) : MachineState :=
  {s with
    pc := 50
    memory := Function.update (Function.update s.memory (s.indices 5) (s.registers 2))
      (s.indices 5 + 1) (s.registers 3)
    indices := Function.update s.indices 5 (s.indices 5 + 2)}

theorem load_T_execute (s : MachineState) (v : ℂ) (hpc : s.pc = 30) (hOne : s.indices 2 = 1)
    (hRe : s.memory (s.indices 4) = v.re) (hIm : s.memory (s.indices 4 + 1) = v.im) :
    execute productProgram 4 s = some (loadedT s v) := by
  simp [execute, step, productProgram, hpc, hOne, hRe, hIm, loadedT,
    Function.update_idem, Nat.add_assoc]

theorem load_old_execute (s : MachineState) (v : ℂ) (hpc : s.pc = 34) (hOne : s.indices 2 = 1)
    (hRe : s.memory (s.indices 5) = v.re) (hIm : s.memory (s.indices 5 + 1) = v.im) :
    execute productProgram 4 s = some (loadedOldProduct s v) := by
  simp [execute, step, productProgram, hpc, hOne, hRe, hIm, loadedOldProduct]

theorem multiply_pair_execute (s : MachineState) (hpc : s.pc = 38) :
    execute productProgram 6 s = some (multipliedPair s) := by
  simp [execute, step, productProgram, hpc, multipliedPair]

theorem add_pair_execute (s : MachineState) (hpc : s.pc = 44) :
    execute productProgram 2 s = some (addedPair s) := by
  simp [execute, step, productProgram, hpc, addedPair]

theorem store_pair_execute (s : MachineState) (hpc : s.pc = 46) (hOne : s.indices 2 = 1) :
    execute productProgram 4 s = some (storedPair s) := by
  simp [execute, step, productProgram, hpc, hOne, storedPair, Function.update_idem, Nat.add_assoc]

def gValue (s : MachineState) : ℂ := ⟨s.registers 8, s.registers 9⟩

def pairResult (s : MachineState) (v old : ℂ) : MachineState :=
  storedPair (addedPair (multipliedPair (loadedOldProduct (loadedT s v) old)))

theorem pairResult_pc_update (s : MachineState) (v old : ℂ) (pc : ℕ) :
    pairResult {s with pc := pc} v old = pairResult s v old := by cases s; rfl

theorem pair_execute (s : MachineState) (v old : ℂ) (hpc : s.pc = 30) (hOne : s.indices 2 = 1)
    (htRe : s.memory (s.indices 4) = v.re) (htIm : s.memory (s.indices 4 + 1) = v.im)
    (hpRe : s.memory (s.indices 5) = old.re) (hpIm : s.memory (s.indices 5 + 1) = old.im) :
    execute productProgram 20 s = some (pairResult s v old) := by
  have hT := load_T_execute s v hpc hOne htRe htIm
  have hP := load_old_execute (loadedT s v) old rfl (by simpa [loadedT] using hOne)
    (by simpa [loadedT] using hpRe) (by simpa [loadedT] using hpIm)
  have hM := multiply_pair_execute (loadedOldProduct (loadedT s v) old) rfl
  have hA := add_pair_execute (multipliedPair (loadedOldProduct (loadedT s v) old)) rfl
  have hS := store_pair_execute (addedPair (multipliedPair (loadedOldProduct (loadedT s v) old))) rfl
    (by simpa [addedPair, multipliedPair, loadedOldProduct, loadedT] using hOne)
  change execute productProgram (4 + 4 + 6 + 2 + 4) s = _
  rw [execute_add, execute_add, execute_add, execute_add, hT, Option.bind_some,
    hP, Option.bind_some, hM, Option.bind_some, hA, Option.bind_some]
  exact hS

theorem pairResult_memory (s : MachineState) (v old : ℂ) :
    (pairResult s v old).memory = writeComplexWord s.memory (s.indices 5) (old + gValue s * v) := by
  simp [pairResult, storedPair, addedPair, multipliedPair, loadedOldProduct, loadedT,
    writeComplexWord, gValue, Complex.mul_re, Complex.mul_im]

theorem pairResult_frame (s : MachineState) (v old : ℂ) :
    (pairResult s v old).pc = 50 ∧
    (pairResult s v old).indices 4 = s.indices 4 + 2 ∧
    (pairResult s v old).indices 5 = s.indices 5 + 2 ∧
    (∀ k, k ≠ 4 → k ≠ 5 → (pairResult s v old).indices k = s.indices k) ∧
    (∀ k, 7 ≤ k → (pairResult s v old).registers k = s.registers k) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [pairResult, storedPair, addedPair, multipliedPair, loadedOldProduct, loadedT]
  · simp [pairResult, storedPair, addedPair, multipliedPair, loadedOldProduct, loadedT]
  · intro k hk4 hk5
    simp only [pairResult, storedPair, addedPair, multipliedPair, loadedOldProduct, loadedT,
      Function.update_of_ne hk4, Function.update_of_ne hk5]
  · intro k hk
    simp only [pairResult, storedPair, addedPair, multipliedPair, loadedOldProduct, loadedT]
    repeat rw [Function.update_of_ne (by omega)]

theorem partialProduct_store (c d : ℕ → ℂ) (L i j N ob : ℕ) (memory : ℕ → ℝ)
    (hMemory : ∀ k < N, readComplexWord memory ob k = (partialProduct c d L i j).coeff k) :
    ∀ k < N,
      readComplexWord (writeComplexWord memory (ob + 2 * (i + j))
        (readComplexWord memory ob (i + j) + c i * d j)) ob k =
        (partialProduct c d L i (j + 1)).coeff k := by
  intro k hk
  by_cases hEq : k = i + j
  · subst k
    rw [readComplexWord_write_same, hMemory _ hk, partialProduct_next]
    simp [Polynomial.coeff_add, Polynomial.coeff_monomial]
  · rw [readComplexWord_write_other _ _ _ _ _ hEq, hMemory _ hk, partialProduct_next]
    simp [Polynomial.coeff_add, Polynomial.coeff_monomial, Ne.symm hEq]

def productInitial (s : MachineState) : MachineState :=
  {s with
    pc := 6
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 9 0) 2 1) 8 2) 0 (s.indices 19)) 1 (s.indices 16)) 10 0}

def productReady (s : MachineState) : MachineState :=
  {s with
    pc := 14
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 10 (s.indices 0 + s.indices 1))
        10 (s.indices 0 + s.indices 1 - 1))
      13 ((s.indices 0 + s.indices 1 - 1) * 2)) 14 0) 5 (s.indices 20)
    registers := Function.update s.registers 7 0}

def zeroWord (s : MachineState) : MachineState :=
  {s with
    pc := 17
    memory := Function.update s.memory (s.indices 5) 0
    indices := Function.update s.indices 5 (s.indices 5 + 1)}

def outerReady (s : MachineState) : MachineState :=
  {s with
    pc := 21
    indices := Function.update (Function.update (Function.update s.indices 6 0)
      3 (s.indices 18)) 11 (s.indices 20)}

def rowReady (s : MachineState) (v : ℂ) : MachineState :=
  {s with
    pc := 29
    registers := Function.update (Function.update s.registers 8 v.re) 9 v.im
    indices := Function.update (Function.update (Function.update (Function.update s.indices
      3 (s.indices 3 + 2)) 7 0) 4 (s.indices 15)) 5 (s.indices 11)}

def rowAdvanced (s : MachineState) : MachineState :=
  {s with pc := 52, indices := Function.update s.indices 11 (s.indices 11 + 2)}

def productFinished (s : MachineState) : MachineState :=
  {s with
    pc := 55
    indices := Function.update (Function.update s.indices 15 (s.indices 20 + s.indices 9))
      16 (s.indices 10 + s.indices 9)}

theorem initial_execute (s : MachineState) (hpc : s.pc = 0) :
    execute productProgram 6 s = some (productInitial s) := by
  simp [execute, step, productProgram, hpc, productInitial]

theorem positive_setup_execute (s : MachineState) (hpc : s.pc = 6)
    (hK : 0 < s.indices 0) (hL : 0 < s.indices 1)
    (hOne : s.indices 2 = 1) (hTwo : s.indices 8 = 2) (hZero : s.indices 9 = 0) :
    execute productProgram 8 s = some (productReady s) := by
  simp [execute, step, productProgram, hpc, hK, hL, hOne, hTwo, hZero, productReady]

theorem zero_word_execute (s : MachineState) (hpc : s.pc = 15)
    (hOne : s.indices 2 = 1) (hZero : s.registers 7 = 0) :
    execute productProgram 2 s = some (zeroWord s) := by
  simp [execute, step, productProgram, hpc, hOne, hZero, zeroWord]

theorem outer_setup_execute (s : MachineState) (hpc : s.pc = 18) (hZero : s.indices 9 = 0) :
    execute productProgram 3 s = some (outerReady s) := by
  simp [execute, step, productProgram, hpc, hZero, outerReady]

theorem row_setup_execute (s : MachineState) (v : ℂ) (hpc : s.pc = 22)
    (hOne : s.indices 2 = 1) (hZero : s.indices 9 = 0)
    (hRe : s.memory (s.indices 3) = v.re) (hIm : s.memory (s.indices 3 + 1) = v.im) :
    execute productProgram 7 s = some (rowReady s v) := by
  simp [execute, step, productProgram, hpc, hOne, hZero, hRe, hIm, rowReady,
    Function.update_idem, Nat.add_assoc]

theorem row_advance_execute (s : MachineState) (hpc : s.pc = 51) (hTwo : s.indices 8 = 2) :
    execute productProgram 1 s = some (rowAdvanced s) := by
  simp [execute, step, productProgram, hpc, hTwo, rowAdvanced]

theorem finished_execute (s : MachineState) (hpc : s.pc = 53) :
    execute productProgram 2 s = some (productFinished s) := by
  simp [execute, step, productProgram, hpc, productFinished]

def protectedIndex (k : ℕ) : Prop :=
  k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ 15 ≤ k

structure ProductFrame (K L N ob : ℕ) (initial : MachineState)
    (indices : ℕ → ℕ) (registers memory : ℕ → ℝ) : Prop where
  countG : indices 0 = K
  countT : indices 1 = L
  one : indices 2 = 1
  two : indices 8 = 2
  zero : indices 9 = 0
  size : indices 10 = N
  metadata : ∀ k, 15 ≤ k → indices k = initial.indices k
  registersFrame : ∀ k, 10 ≤ k → registers k = initial.registers k
  outside : ∀ a, a < ob ∨ ob + 2 * N ≤ a → memory a = initial.memory a

abbrev Frame (K L N ob : ℕ) (initial s : MachineState) : Prop :=
  ProductFrame K L N ob initial s.indices s.registers s.memory

theorem frame_transfer (K L N ob : ℕ) (initial s s' : MachineState)
    (h : Frame K L N ob initial s)
    (hi : ∀ k, protectedIndex k → s'.indices k = s.indices k)
    (hr : ∀ k, 10 ≤ k → s'.registers k = s.registers k)
    (hm : ∀ a, a < ob ∨ ob + 2 * N ≤ a → s'.memory a = s.memory a) :
    Frame K L N ob initial s' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hi 0 (by simp [protectedIndex])]; exact h.countG
  · rw [hi 1 (by simp [protectedIndex])]; exact h.countT
  · rw [hi 2 (by simp [protectedIndex])]; exact h.one
  · rw [hi 8 (by simp [protectedIndex])]; exact h.two
  · rw [hi 9 (by simp [protectedIndex])]; exact h.zero
  · rw [hi 10 (by simp [protectedIndex])]; exact h.size
  · intro k hk
    rw [hi k (by simp [protectedIndex, hk])]
    exact h.metadata k hk
  · intro k hk
    exact (hr k hk).trans (h.registersFrame k hk)
  · intro a ha
    exact (hm a ha).trans (h.outside a ha)

structure ZeroData (K L N ob : ℕ) (initial : MachineState) (j : ℕ)
    (indices : ℕ → ℕ) (registers memory : ℕ → ℝ) : Prop
    extends ProductFrame K L N ob initial indices registers memory where
  words : indices 13 = 2 * N
  counter : indices 14 = j
  pointer : indices 5 = ob + j
  zeroRegister : registers 7 = 0
  cleared : ∀ a < j, memory (ob + a) = 0

abbrev ZeroInv (K L N ob : ℕ) (initial : MachineState) (j : ℕ) (s : MachineState) : Prop :=
  ZeroData K L N ob initial j s.indices s.registers s.memory

theorem zeroWord_pc_update (s : MachineState) (pc : ℕ) :
    zeroWord {s with pc := pc} = zeroWord s := by cases s; rfl

theorem zero_next (K L N ob : ℕ) (initial : MachineState) (j : ℕ) (s : MachineState)
    (hj : j < 2 * N) (h : ZeroInv K L N ob initial j s) :
    ZeroInv K L N ob initial (j + 1) (countedLoopBump (zeroWord s) 14 2 14) := by
  let next := countedLoopBump (zeroWord s) 14 2 14
  have hf : Frame K L N ob initial next := by
    apply frame_transfer K L N ob initial s next h.toProductFrame
    · intro k hk
      have hk5 : k ≠ 5 := by dsimp [protectedIndex] at hk; omega
      have hk14 : k ≠ 14 := by dsimp [protectedIndex] at hk; omega
      simp only [next, countedLoopBump, zeroWord, Function.update_of_ne hk14, Function.update_of_ne hk5]
    · intro k hk
      rfl
    · intro a ha
      change Function.update s.memory (s.indices 5) 0 a = s.memory a
      rw [Function.update_of_ne (by rw [h.pointer]; omega)]
  refine ⟨hf, ?_, ?_, ?_, h.zeroRegister, ?_⟩
  · simpa only [next, countedLoopBump, zeroWord,
      Function.update_of_ne (by decide : (13 : ℕ) ≠ 14),
      Function.update_of_ne (by decide : (13 : ℕ) ≠ 5)] using h.words
  · change (zeroWord s).indices 14 + (zeroWord s).indices 2 = j + 1
    simp only [zeroWord, Function.update_of_ne (by decide : (14 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 5), h.counter, h.one]
  · change Function.update (zeroWord s).indices 14
      ((zeroWord s).indices 14 + (zeroWord s).indices 2) 5 = ob + (j + 1)
    rw [Function.update_of_ne (by decide : (5 : ℕ) ≠ 14)]
    change s.indices 5 + 1 = _
    rw [h.pointer]
    omega
  · intro a ha
    change Function.update s.memory (s.indices 5) 0 (ob + a) = 0
    by_cases haj : a < j
    · rw [Function.update_of_ne (by rw [h.pointer]; omega)]
      exact h.cleared a haj
    · have haj : a = j := by omega
      subst a
      rw [h.pointer, Function.update_self]

theorem productReady_frame (K L ob : ℕ) (initial : MachineState)
    (hK : initial.indices 19 = K) (hL : initial.indices 16 = L) :
    Frame K L (K + L - 1) ob initial (productReady (productInitial initial)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [productReady, productInitial, hK]
  · simp [productReady, productInitial, hL]
  · simp [productReady, productInitial]
  · simp [productReady, productInitial]
  · simp [productReady, productInitial]
  · simp [productReady, productInitial, hK, hL]
  · intro k hk
    simp only [productReady, productInitial]
    repeat rw [Function.update_of_ne (by omega)]
  · intro k hk
    simp only [productReady, productInitial]
    repeat rw [Function.update_of_ne (by omega)]
  · intro a ha
    rfl

theorem productReady_zeroInvariant (K L ob : ℕ) (initial : MachineState)
    (hK : initial.indices 19 = K) (hL : initial.indices 16 = L) (hOb : initial.indices 20 = ob) :
    ZeroInv K L (K + L - 1) ob initial 0 (productReady (productInitial initial)) := by
  refine ⟨productReady_frame K L ob initial hK hL, ?_, ?_, ?_, ?_, ?_⟩
  · simp [productReady, productInitial, hK, hL, Nat.mul_comm]
  · simp [productReady, productInitial]
  · simp [productReady, productInitial, hOb]
  · simp [productReady, productInitial]
  · intro a ha
    omega

/-- Concrete word clearing, with every store/address/counter/guard charged. -/
theorem zero_loop (K L N ob : ℕ) (initial s : MachineState) (hpc : s.pc = 14)
    (h : ZeroInv K L N ob initial 0 s) :
    ∃ (t : ℕ) (final : MachineState), execute productProgram t s = some final ∧
      final.pc = 18 ∧ ZeroInv K L N ob initial (2 * N) final ∧ t ≤ 8 * N + 1 := by
  have hBody : ∀ (j : ℕ) (a : MachineState), j < 2 * N → a.pc = 14 →
      a.indices 14 = j → a.indices 13 = 2 * N → a.indices 2 = 1 →
      ZeroInv K L N ob initial j a →
      ∃ (t : ℕ) (b : MachineState), execute productProgram t {a with pc := 15} = some b ∧
        t ≤ 2 ∧ b.pc = 17 ∧ b.indices 14 = j ∧ b.indices 13 = 2 * N ∧ b.indices 2 = 1 ∧
        ZeroInv K L N ob initial (j + 1) (countedLoopBump b 14 2 14) := by
    intro j a hj hpa hca hna hoa ha
    refine ⟨2, zeroWord a, ?_, by omega, rfl, ?_, ?_, ?_, zero_next K L N ob initial j a hj ha⟩
    · simpa only [zeroWord_pc_update] using zero_word_execute {a with pc := 15} rfl hoa ha.zeroRegister
    · simpa [zeroWord] using hca
    · simpa [zeroWord] using hna
    · simpa [zeroWord] using hoa
  obtain ⟨t, final, he, hp, hc, hn, ho, hi, ht⟩ :=
    countedLoop_execution productProgram 14 13 2 14 15 17 18 (2 * N) 2
      (by decide) (by decide) rfl rfl (ZeroInv K L N ob initial) hBody
      (2 * N) 0 s (by omega) hpc h.counter h.words h.one h
  change ZeroInv K L N ob initial (2 * N) final at hi
  refine ⟨t, final, he, hp, hi, ?_⟩
  omega

theorem outside_of_disjoint {a len b size x : ℕ}
    (h : Disjoint (Set.Ico a (a + len)) (Set.Ico b (b + size)))
    (hx : b ≤ x ∧ x < b + size) : x < a ∨ a + len ≤ x := by
  by_cases ha : x < a
  · exact Or.inl ha
  · right
    by_contra hb
    exact Set.disjoint_left.mp h ⟨by omega, by omega⟩ hx

theorem input_word_preserved (K L N ob base size : ℕ) (initial s : MachineState)
    (h : Frame K L N ob initial s)
    (hDisjoint : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico base (base + 2 * size)))
    (i : ℕ) (hi : i < size) :
    readComplexWord s.memory base i = readComplexWord initial.memory base i := by
  apply Complex.ext
  · exact h.outside _ (outside_of_disjoint hDisjoint ⟨by omega, by omega⟩)
  · exact h.outside _ (outside_of_disjoint hDisjoint ⟨by omega, by omega⟩)

structure InnerData (K L N gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState) (i j : ℕ)
    (indices : ℕ → ℕ) (registers memory : ℕ → ℝ) : Prop
    extends ProductFrame K L N ob initial indices registers memory where
  outerCounter : indices 6 = i
  counter : indices 7 = j
  gPointer : indices 3 = gb + 2 * (i + 1)
  tPointer : indices 4 = tb + 2 * j
  pPointer : indices 5 = ob + 2 * (i + j)
  rowPointer : indices 11 = ob + 2 * i
  gValue : (⟨registers 8, registers 9⟩ : ℂ) = c i
  values : ∀ k < N, readComplexWord memory ob k = (partialProduct c d L i j).coeff k

abbrev InnerInv (K L N gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState)
    (i j : ℕ) (s : MachineState) : Prop :=
  InnerData K L N gb tb ob c d initial i j s.indices s.registers s.memory

theorem pairResult_gValue (s : MachineState) (v old : ℂ) :
    gValue (pairResult s v old) = gValue s := by
  apply Complex.ext
  · exact (pairResult_frame s v old).2.2.2.2 8 (by omega)
  · exact (pairResult_frame s v old).2.2.2.2 9 (by omega)

/-- An actual twenty-transition coefficient multiply/add/store. Its two source
T words and two current-result words are read from ordinary memory. -/
theorem inner_body (K L N gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState)
    (i j : ℕ) (s : MachineState) (hi : i < K) (hj : j < L) (hN : N = K + L - 1)
    (h : InnerInv K L N gb tb ob c d initial i j s)
    (hT : ∀ j < L, readComplexWord initial.memory tb j = d j)
    (hDisjoint : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico tb (tb + 2 * L))) :
    ∃ row : MachineState, execute productProgram 20 {s with pc := 30} = some row ∧
      row.pc = 50 ∧ row.indices 7 = j ∧ row.indices 1 = L ∧ row.indices 2 = 1 ∧
      InnerInv K L N gb tb ob c d initial i (j + 1) (countedLoopBump row 7 2 29) := by
  have hIndex : i + j < N := by omega
  have hTNow := (input_word_preserved K L N ob tb L initial s h.toProductFrame hDisjoint j hj).trans
    (hT j hj)
  let old := readComplexWord s.memory ob (i + j)
  have htRe : s.memory (s.indices 4) = (d j).re := by
    rw [h.tPointer]
    exact congrArg Complex.re hTNow
  have htIm : s.memory (s.indices 4 + 1) = (d j).im := by
    rw [h.tPointer]
    exact congrArg Complex.im hTNow
  have hpRe : s.memory (s.indices 5) = old.re := by rw [h.pPointer]; rfl
  have hpIm : s.memory (s.indices 5 + 1) = old.im := by rw [h.pPointer]; rfl
  let row := pairResult s (d j) old
  let next := countedLoopBump row 7 2 29
  have hf := pairResult_frame s (d j) old
  have he : execute productProgram 20 {s with pc := 30} = some row := by
    simpa only [pairResult_pc_update] using
      pair_execute {s with pc := 30} (d j) old rfl h.one htRe htIm hpRe hpIm
  have hRow (k : ℕ) (hk4 : k ≠ 4) (hk5 : k ≠ 5) : row.indices k = s.indices k :=
    hf.2.2.2.1 k hk4 hk5
  have hNext (k : ℕ) (hk7 : k ≠ 7) (hk4 : k ≠ 4) (hk5 : k ≠ 5) :
      next.indices k = s.indices k := by
    simp only [next, countedLoopBump, Function.update_of_ne hk7]
    exact hRow k hk4 hk5
  have hFrame : Frame K L N ob initial next := by
    apply frame_transfer K L N ob initial s next h.toProductFrame
    · intro k hk
      have hk4 : k ≠ 4 := by dsimp [protectedIndex] at hk; omega
      have hk5 : k ≠ 5 := by dsimp [protectedIndex] at hk; omega
      have hk7 : k ≠ 7 := by dsimp [protectedIndex] at hk; omega
      exact hNext k hk7 hk4 hk5
    · intro k hk
      exact hf.2.2.2.2 k (by omega)
    · intro a ha
      change row.memory a = s.memory a
      rw [pairResult_memory]
      apply writeComplexWord_other
      · rw [h.pPointer]
        omega
      · rw [h.pPointer]
        omega
  refine ⟨row, he, hf.1, (hRow 7 (by omega) (by omega)).trans h.counter,
    (hRow 1 (by omega) (by omega)).trans h.countT,
    (hRow 2 (by omega) (by omega)).trans h.one, ?_⟩
  refine ⟨hFrame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hNext 6 (by omega) (by omega) (by omega)).trans h.outerCounter
  · change row.indices 7 + row.indices 2 = j + 1
    rw [hRow 7 (by omega) (by omega), hRow 2 (by omega) (by omega), h.counter, h.one]
  · exact (hNext 3 (by omega) (by omega) (by omega)).trans h.gPointer
  · change Function.update row.indices 7 (row.indices 7 + row.indices 2) 4 = _
    rw [Function.update_of_ne (by decide : (4 : ℕ) ≠ 7), hf.2.1, h.tPointer]
    omega
  · change Function.update row.indices 7 (row.indices 7 + row.indices 2) 5 = _
    rw [Function.update_of_ne (by decide : (5 : ℕ) ≠ 7), hf.2.2.1, h.pPointer]
    omega
  · exact (hNext 11 (by omega) (by omega) (by omega)).trans h.rowPointer
  · change gValue row = c i
    rw [pairResult_gValue]
    exact h.gValue
  · intro k hk
    change readComplexWord row.memory ob k = _
    rw [pairResult_memory, h.pPointer, show gValue s = c i from h.gValue]
    exact partialProduct_store c d L i j N ob s.memory h.values k hk

/-- All concrete pair executions are instantiated in the counted loop rule. -/
theorem inner_loop (K L N gb tb ob : ℕ) (c d : ℕ → ℂ) (initial s : MachineState)
    (i : ℕ) (hi : i < K) (hN : N = K + L - 1) (hpc : s.pc = 29)
    (h : InnerInv K L N gb tb ob c d initial i 0 s)
    (hT : ∀ j < L, readComplexWord initial.memory tb j = d j)
    (hDisjoint : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico tb (tb + 2 * L))) :
    ∃ (t : ℕ) (final : MachineState), execute productProgram t s = some final ∧
      final.pc = 51 ∧ InnerInv K L N gb tb ob c d initial i L final ∧ t ≤ 22 * L + 1 := by
  have hBody : ∀ (j : ℕ) (a : MachineState), j < L → a.pc = 29 →
      a.indices 7 = j → a.indices 1 = L → a.indices 2 = 1 →
      InnerInv K L N gb tb ob c d initial i j a →
      ∃ (t : ℕ) (b : MachineState), execute productProgram t {a with pc := 30} = some b ∧
        t ≤ 20 ∧ b.pc = 50 ∧ b.indices 7 = j ∧ b.indices 1 = L ∧ b.indices 2 = 1 ∧
        InnerInv K L N gb tb ob c d initial i (j + 1) (countedLoopBump b 7 2 29) := by
    intro j a hj hpa hca hna hoa ha
    obtain ⟨row, he, hp, hc, hn, ho, hiNext⟩ :=
      inner_body K L N gb tb ob c d initial i j a hi hj hN ha hT hDisjoint
    exact ⟨20, row, he, by omega, hp, hc, hn, ho, hiNext⟩
  obtain ⟨t, final, he, hp, hc, hn, ho, hiFinal, ht⟩ :=
    countedLoop_execution productProgram 7 1 2 29 30 50 51 L 20
      (by decide) (by decide) rfl rfl (InnerInv K L N gb tb ob c d initial i) hBody
      L 0 s (by omega) hpc h.counter h.countT h.one h
  change InnerInv K L N gb tb ob c d initial i L final at hiFinal
  refine ⟨t, final, he, hp, hiFinal, ?_⟩
  omega

structure OuterData (K L N gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState) (i : ℕ)
    (indices : ℕ → ℕ) (registers memory : ℕ → ℝ) : Prop
    extends ProductFrame K L N ob initial indices registers memory where
  counter : indices 6 = i
  gPointer : indices 3 = gb + 2 * i
  rowPointer : indices 11 = ob + 2 * i
  values : ∀ k < N, readComplexWord memory ob k =
    (tablePolynomial c i * tablePolynomial d L).coeff k

abbrev OuterInv (K L N gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState)
    (i : ℕ) (s : MachineState) : Prop :=
  OuterData K L N gb tb ob c d initial i s.indices s.registers s.memory

theorem outerReady_pc_update (s : MachineState) (pc : ℕ) :
    outerReady {s with pc := pc} = outerReady s := by cases s; rfl

theorem rowReady_pc_update (s : MachineState) (v : ℂ) (pc : ℕ) :
    rowReady {s with pc := pc} v = rowReady s v := by cases s; rfl

theorem outerReady_invariant (K L N gb tb ob : ℕ) (c d : ℕ → ℂ)
    (initial s : MachineState) (h : ZeroInv K L N ob initial (2 * N) s)
    (hGb : initial.indices 18 = gb) (hOb : initial.indices 20 = ob) :
    OuterInv K L N gb tb ob c d initial 0 (outerReady s) := by
  have hf : Frame K L N ob initial (outerReady s) := by
    apply frame_transfer K L N ob initial s (outerReady s) h.toProductFrame
    · intro k hk
      simp only [outerReady]
      repeat rw [Function.update_of_ne (by dsimp [protectedIndex] at hk; omega)]
    · intro k hk; rfl
    · intro a ha; rfl
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · simp [outerReady]
  · simp [outerReady, h.metadata 18 (by omega), hGb]
  · simp [outerReady, h.metadata 20 (by omega), hOb]
  · intro k hk
    simp only [tablePolynomial_zero, zero_mul, Polynomial.coeff_zero]
    apply Complex.ext
    · exact h.cleared (2 * k) (by omega)
    · exact h.cleared (2 * k + 1) (by omega)

theorem rowReady_invariant (K L N gb tb ob : ℕ) (c d : ℕ → ℂ)
    (initial s : MachineState) (i : ℕ)
    (h : OuterInv K L N gb tb ob c d initial i s) (hTb : initial.indices 15 = tb) :
    InnerInv K L N gb tb ob c d initial i 0 (rowReady s (c i)) := by
  have hf : Frame K L N ob initial (rowReady s (c i)) := by
    apply frame_transfer K L N ob initial s (rowReady s (c i)) h.toProductFrame
    · intro k hk
      simp only [rowReady]
      repeat rw [Function.update_of_ne (by dsimp [protectedIndex] at hk; omega)]
    · intro k hk
      simp only [rowReady]
      repeat rw [Function.update_of_ne (by omega)]
    · intro a ha; rfl
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [rowReady] using h.counter
  · simp [rowReady]
  · simp only [rowReady, Function.update_of_ne (by decide : (3 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 7), Function.update_self]
    rw [h.gPointer]; omega
  · simp [rowReady, h.metadata 15 (by omega), hTb]
  · simpa [rowReady] using h.rowPointer
  · simpa [rowReady] using h.rowPointer
  · simp [rowReady]
  · intro k hk
    simpa only [rowReady, partialProduct_at_start] using h.values k hk

theorem rowAdvanced_invariant (K L N gb tb ob : ℕ) (c d : ℕ → ℂ)
    (initial s : MachineState) (i : ℕ)
    (h : InnerInv K L N gb tb ob c d initial i L s) :
    OuterInv K L N gb tb ob c d initial (i + 1)
      (countedLoopBump (rowAdvanced s) 6 2 21) := by
  let next := countedLoopBump (rowAdvanced s) 6 2 21
  have hf : Frame K L N ob initial next := by
    apply frame_transfer K L N ob initial s next h.toProductFrame
    · intro k hk
      simp only [next, countedLoopBump, rowAdvanced]
      repeat rw [Function.update_of_ne (by dsimp [protectedIndex] at hk; omega)]
    · intro k hk; rfl
    · intro a ha; rfl
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · change (rowAdvanced s).indices 6 + (rowAdvanced s).indices 2 = i + 1
    simp [rowAdvanced, h.outerCounter, h.one]
  · simpa [next, countedLoopBump, rowAdvanced] using h.gPointer
  · change Function.update (rowAdvanced s).indices 6
      ((rowAdvanced s).indices 6 + (rowAdvanced s).indices 2) 11 = _
    rw [Function.update_of_ne (by decide : (11 : ℕ) ≠ 6)]
    change s.indices 11 + 2 = _
    rw [h.rowPointer]; omega
  · intro k hk
    change readComplexWord s.memory ob k = _
    rw [h.values k hk, partialProduct_next_row, partialProduct_at_start]

/-- An entire concrete convolution row: seven setup instructions, the actual
pair loop, then one row-pointer advance. -/
theorem outer_body (K L N gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState)
    (i : ℕ) (s : MachineState) (hi : i < K) (hN : N = K + L - 1)
    (h : OuterInv K L N gb tb ob c d initial i s) (hTb : initial.indices 15 = tb)
    (hG : ∀ i < K, readComplexWord initial.memory gb i = c i)
    (hT : ∀ j < L, readComplexWord initial.memory tb j = d j)
    (hDisjointG : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico gb (gb + 2 * K)))
    (hDisjointT : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico tb (tb + 2 * L))) :
    ∃ (t : ℕ) (row : MachineState), execute productProgram t {s with pc := 22} = some row ∧
      t ≤ 22 * L + 9 ∧ row.pc = 52 ∧ row.indices 6 = i ∧ row.indices 0 = K ∧
      row.indices 2 = 1 ∧ OuterInv K L N gb tb ob c d initial (i + 1)
        (countedLoopBump row 6 2 21) := by
  have hGNow := (input_word_preserved K L N ob gb K initial s h.toProductFrame
    hDisjointG i hi).trans (hG i hi)
  have hgRe : s.memory (s.indices 3) = (c i).re := by
    rw [h.gPointer]; exact congrArg Complex.re hGNow
  have hgIm : s.memory (s.indices 3 + 1) = (c i).im := by
    rw [h.gPointer]; exact congrArg Complex.im hGNow
  have hSetup : execute productProgram 7 {s with pc := 22} = some (rowReady s (c i)) := by
    simpa only [rowReady_pc_update] using
      row_setup_execute {s with pc := 22} (c i) rfl h.one h.zero hgRe hgIm
  obtain ⟨t, inner, he, hp, hiFinal, ht⟩ :=
    inner_loop K L N gb tb ob c d initial (rowReady s (c i)) i hi hN rfl
      (rowReady_invariant K L N gb tb ob c d initial s i h hTb) hT hDisjointT
  have hAdvance := row_advance_execute inner hp hiFinal.two
  refine ⟨7 + t + 1, rowAdvanced inner, ?_, by omega, rfl, ?_, ?_, ?_,
    rowAdvanced_invariant K L N gb tb ob c d initial inner i hiFinal⟩
  · rw [execute_add, execute_add, hSetup, Option.bind_some, he, Option.bind_some]
    exact hAdvance
  · simpa [rowAdvanced] using hiFinal.outerCounter
  · simpa [rowAdvanced] using hiFinal.countG
  · simpa [rowAdvanced] using hiFinal.one

theorem outer_loop (K L N gb tb ob : ℕ) (c d : ℕ → ℂ) (initial s : MachineState)
    (hN : N = K + L - 1) (hpc : s.pc = 21)
    (h : OuterInv K L N gb tb ob c d initial 0 s) (hTb : initial.indices 15 = tb)
    (hG : ∀ i < K, readComplexWord initial.memory gb i = c i)
    (hT : ∀ j < L, readComplexWord initial.memory tb j = d j)
    (hDisjointG : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico gb (gb + 2 * K)))
    (hDisjointT : Disjoint (Set.Ico ob (ob + 2 * N)) (Set.Ico tb (tb + 2 * L))) :
    ∃ (t : ℕ) (final : MachineState), execute productProgram t s = some final ∧
      final.pc = 53 ∧ OuterInv K L N gb tb ob c d initial K final ∧
      t ≤ K * (22 * L + 11) + 1 := by
  have hBody : ∀ (i : ℕ) (a : MachineState), i < K → a.pc = 21 →
      a.indices 6 = i → a.indices 0 = K → a.indices 2 = 1 →
      OuterInv K L N gb tb ob c d initial i a →
      ∃ (t : ℕ) (b : MachineState), execute productProgram t {a with pc := 22} = some b ∧
        t ≤ 22 * L + 9 ∧ b.pc = 52 ∧ b.indices 6 = i ∧ b.indices 0 = K ∧
        b.indices 2 = 1 ∧ OuterInv K L N gb tb ob c d initial (i + 1)
          (countedLoopBump b 6 2 21) := by
    intro i a hi hpa hca hna hoa ha
    exact outer_body K L N gb tb ob c d initial i a hi hN ha hTb hG hT hDisjointG hDisjointT
  obtain ⟨t, final, he, hp, hc, hn, ho, hiFinal, ht⟩ :=
    countedLoop_execution productProgram 6 0 2 21 22 52 53 K (22 * L + 9)
      (by decide) (by decide) rfl rfl (OuterInv K L N gb tb ob c d initial) hBody
      K 0 s (by omega) hpc h.counter h.countG h.one h
  change OuterInv K L N gb tb ob c d initial K final at hiFinal
  exact ⟨t, final, he, hp, hiFinal, ht⟩

/-- Exact ordinary-memory output and protected caller state. The output span may
be empty; the two input spans need only be disjoint from that output span. -/
structure ProductOutput (K L gb tb ob : ℕ) (c d : ℕ → ℂ) (initial final : MachineState) : Prop where
  halted : Halted productProgram final
  pc : final.pc = 55
  base : final.indices 15 = ob
  count : final.indices 16 = productCount K L
  values : ∀ k < productCount K L, readComplexWord final.memory ob k =
    (tablePolynomial c K * tablePolynomial d L).coeff k
  metadata : ∀ k, 17 ≤ k → final.indices k = initial.indices k
  registersFrame : ∀ k, 10 ≤ k → final.registers k = initial.registers k
  outside : ∀ a, a < ob ∨ ob + 2 * productCount K L ≤ a → final.memory a = initial.memory a

theorem productProgram_positive (K L gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hK : initial.indices 19 = K) (hL : initial.indices 16 = L)
    (hGb : initial.indices 18 = gb) (hTb : initial.indices 15 = tb) (hOb : initial.indices 20 = ob)
    (hKpos : 0 < K) (hLpos : 0 < L)
    (hG : ∀ i < K, readComplexWord initial.memory gb i = c i)
    (hT : ∀ j < L, readComplexWord initial.memory tb j = d j)
    (hDisjointG : Disjoint (Set.Ico ob (ob + 2 * productCount K L)) (Set.Ico gb (gb + 2 * K)))
    (hDisjointT : Disjoint (Set.Ico ob (ob + 2 * productCount K L)) (Set.Ico tb (tb + 2 * L))) :
    ∃ (t : ℕ) (final : MachineState), execute productProgram t initial = some final ∧
      t ≤ 62 * (K * L + 1) ∧ ProductOutput K L gb tb ob c d initial final := by
  have hSize : productCount K L = K + L - 1 := by
    unfold productCount
    rw [ite_eq_right (by omega)]
  have hSetup : execute productProgram 14 initial = some (productReady (productInitial initial)) := by
    rw [show 14 = 6 + 8 from rfl, execute_add, initial_execute initial hpc, Option.bind_some]
    apply positive_setup_execute
    · rfl
    · simpa [productInitial, hK] using hKpos
    · simpa [productInitial, hL] using hLpos
    · simp [productInitial]
    · simp [productInitial]
    · simp [productInitial]
  obtain ⟨tz, zero, hz, hpz, hiz, htz⟩ := zero_loop K L (K + L - 1) ob initial
    (productReady (productInitial initial)) rfl (productReady_zeroInvariant K L ob initial hK hL hOb)
  have hOuterSetup := outer_setup_execute zero hpz hiz.zero
  obtain ⟨tOuter, outer, ho, hpo, hio, hto⟩ := outer_loop K L (K + L - 1) gb tb ob c d initial
    (outerReady zero) rfl rfl (outerReady_invariant K L (K + L - 1) gb tb ob c d initial zero hiz hGb hOb)
    hTb hG hT (by simpa [hSize] using hDisjointG) (by simpa [hSize] using hDisjointT)
  have hFinish := finished_execute outer hpo
  have hKl : K ≤ K * L := Nat.le_mul_of_pos_right K hLpos
  have hLk : L ≤ K * L := by simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right L hKpos
  have hN : K + L - 1 ≤ K * L := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    simp only [Nat.succ_eq_add_one]
    rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega]
    nlinarith [Nat.zero_le (a * b)]
  refine ⟨14 + tz + 3 + tOuter + 2, productFinished outer, ?_, ?_, ?_⟩
  · rw [execute_add, execute_add, execute_add, execute_add, hSetup, Option.bind_some,
      hz, Option.bind_some, hOuterSetup, Option.bind_some, ho, Option.bind_some]
    exact hFinish
  · nlinarith
  · refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Halted, productFinished, productProgram]
    · simp [productFinished, hio.metadata 20 (by omega), hOb, hio.zero]
    · simp [productFinished, hio.size, hio.zero, hSize]
    · intro k hk
      exact hio.values k (by simpa [hSize] using hk)
    · intro k hk
      simp only [productFinished]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hio.metadata k (by omega)
    · exact hio.registersFrame
    · intro a ha
      exact hio.outside a (by simpa [hSize] using ha)

theorem productProgram_empty (K L gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hK : initial.indices 19 = K) (hL : initial.indices 16 = L)
    (hOb : initial.indices 20 = ob) (hEmpty : K = 0 ∨ L = 0) :
    ∃ (t : ℕ) (final : MachineState), execute productProgram t initial = some final ∧
      t ≤ 62 * (K * L + 1) ∧ ProductOutput K L gb tb ob c d initial final := by
  have hCount : productCount K L = 0 := by simp [productCount, hEmpty]
  let result := productFinished (productInitial initial)
  have hOut : ProductOutput K L gb tb ob c d initial result := by
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [result, Halted, productFinished, productProgram]
    · simp [result, productFinished, productInitial, hOb]
    · simp [result, productFinished, productInitial, hCount]
    · intro k hk; omega
    · intro k hk
      simp only [result, productFinished, productInitial]
      repeat rw [Function.update_of_ne (by omega)]
    · intro k hk; rfl
    · intro a ha; rfl
  by_cases hZeroK : K = 0
  · refine ⟨9, result, ?_, by omega, hOut⟩
    rw [show 9 = 6 + 3 from rfl, execute_add, initial_execute initial hpc, Option.bind_some]
    simp [execute, step, productProgram, productInitial, productFinished, result, hK, hZeroK]
  · have hZeroL : L = 0 := hEmpty.resolve_left hZeroK
    refine ⟨10, result, ?_, by omega, hOut⟩
    rw [show 10 = 6 + 4 from rfl, execute_add, initial_execute initial hpc, Option.bind_some]
    simp [execute, step, productProgram, productInitial, productFinished, result, hK, hL,
      hZeroK, hZeroL, Nat.pos_of_ne_zero hZeroK]

/-- Full fixed-program convolution, with ordinary input tables, all memory
accesses and loop guards included. Empty tables and constants are allowed. -/
theorem productProgram_correct (K L gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hK : initial.indices 19 = K) (hL : initial.indices 16 = L)
    (hGb : initial.indices 18 = gb) (hTb : initial.indices 15 = tb) (hOb : initial.indices 20 = ob)
    (hG : ∀ i < K, readComplexWord initial.memory gb i = c i)
    (hT : ∀ j < L, readComplexWord initial.memory tb j = d j)
    (hDisjointG : Disjoint (Set.Ico ob (ob + 2 * productCount K L)) (Set.Ico gb (gb + 2 * K)))
    (hDisjointT : Disjoint (Set.Ico ob (ob + 2 * productCount K L)) (Set.Ico tb (tb + 2 * L))) :
    ∃ (t : ℕ) (final : MachineState), execute productProgram t initial = some final ∧
      t ≤ 62 * (K * L + 1) ∧ ProductOutput K L gb tb ob c d initial final := by
  by_cases hEmpty : K = 0 ∨ L = 0
  · exact productProgram_empty K L gb tb ob c d initial hpc hK hL hOb hEmpty
  · exact productProgram_positive K L gb tb ob c d initial hpc hK hL hGb hTb hOb
      (by omega) (by omega) hG hT hDisjointG hDisjointT

/-- Relocation preserves the exact trace and all data frames. The caller's
replacement stop instruction is fetched and remains unexecuted. -/
theorem productProgram_in_caller (before after : Program) (stop : Instruction)
    (K L gb tb ob : ℕ) (c d : ℕ → ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hK : initial.indices 19 = K) (hL : initial.indices 16 = L)
    (hGb : initial.indices 18 = gb) (hTb : initial.indices 15 = tb) (hOb : initial.indices 20 = ob)
    (hG : ∀ i < K, readComplexWord initial.memory gb i = c i)
    (hT : ∀ j < L, readComplexWord initial.memory tb j = d j)
    (hDisjointG : Disjoint (Set.Ico ob (ob + 2 * productCount K L)) (Set.Ico gb (gb + 2 * K)))
    (hDisjointT : Disjoint (Set.Ico ob (ob + 2 * productCount K L)) (Set.Ico tb (tb + 2 * L))) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before productProgram after stop) t initial = some final ∧
      t ≤ 62 * (K * L + 1) ∧
      (embedProgram before productProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 55 ∧ final.indices 15 = ob ∧
      final.indices 16 = productCount K L ∧
      (∀ k < productCount K L, readComplexWord final.memory ob k =
        (tablePolynomial c K * tablePolynomial d L).coeff k) ∧
      (∀ k, 17 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 10 ≤ k → final.registers k = initial.registers k) ∧
      (∀ a, a < ob ∨ ob + 2 * productCount K L ≤ a → final.memory a = initial.memory a) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨t, result, he, ht, ho⟩ := productProgram_correct K L gb tb ob c d source rfl
    hK hL hGb hTb hOb hG hT hDisjointG hDisjointT
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length result, ?_, ht, ?_, ?_, ho.base, ho.count,
    ho.values, ho.metadata, ho.registersFrame, ho.outside⟩
  · have h := embedProgram_execute before productProgram after stop t source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before productProgram after stop result ho.halted
  · change before.length + result.pc = _
    rw [ho.pc]

/-- Ordinary ascending coefficient arrays for arbitrary polynomials of bounded
degree produce every true product coefficient, including zero polynomials. -/
theorem productProgram_polynomial (D M gb tb ob : ℕ) (p q : Polynomial ℂ)
    (hDegreeP : p.natDegree ≤ D) (hDegreeQ : q.natDegree ≤ M) (initial : MachineState)
    (hpc : initial.pc = 0) (hK : initial.indices 19 = D + 1) (hL : initial.indices 16 = M + 1)
    (hGb : initial.indices 18 = gb) (hTb : initial.indices 15 = tb) (hOb : initial.indices 20 = ob)
    (hG : ∀ i ≤ D, readComplexWord initial.memory gb i = p.coeff i)
    (hT : ∀ j ≤ M, readComplexWord initial.memory tb j = q.coeff j)
    (hDisjointG : Disjoint (Set.Ico ob (ob + 2 * (D + M + 1))) (Set.Ico gb (gb + 2 * (D + 1))))
    (hDisjointT : Disjoint (Set.Ico ob (ob + 2 * (D + M + 1))) (Set.Ico tb (tb + 2 * (M + 1)))) :
    ∃ (t : ℕ) (final : MachineState), execute productProgram t initial = some final ∧
      t ≤ 62 * ((D + 1) * (M + 1) + 1) ∧ Halted productProgram final ∧ final.pc = 55 ∧
      final.indices 15 = ob ∧ final.indices 16 = D + M + 1 ∧
      (∀ k ≤ D + M, readComplexWord final.memory ob k = (p * q).coeff k) ∧
      (∀ k, 17 ≤ k → final.indices k = initial.indices k) ∧
      (∀ k, 10 ≤ k → final.registers k = initial.registers k) ∧
      (∀ a, a < ob ∨ ob + 2 * (D + M + 1) ≤ a → final.memory a = initial.memory a) := by
  have hCount : productCount (D + 1) (M + 1) = D + M + 1 := by simp [productCount]; omega
  obtain ⟨t, final, he, ht, ho⟩ := productProgram_correct (D + 1) (M + 1) gb tb ob p.coeff q.coeff
    initial hpc hK hL hGb hTb hOb (fun i hi => hG i (by omega)) (fun j hj => hT j (by omega))
    (by simpa [hCount] using hDisjointG) (by simpa [hCount] using hDisjointT)
  refine ⟨t, final, he, ht, ho.halted, ho.pc, ho.base, ho.count.trans hCount, ?_,
    ho.metadata, ho.registersFrame, ?_⟩
  · intro k hk
    have h := ho.values k (by rw [hCount]; omega)
    rw [tablePolynomial_coefficients p (D + 1) (by omega),
      tablePolynomial_coefficients q (M + 1) (by omega)] at h
    exact h
  · intro a ha
    exact ho.outside a (by simpa [hCount] using ha)

end NLAPolynomialCoefficientProduct

end

/-! Actual fixed106-entry computed budget, Taylor and weighted product constructor without table or budget witnesses. -/

noncomputable section

namespace NLAWeightedPolynomialPreprocess

open Polynomial DeterministicSpectralRegularisation
open NLAPolynomialCoefficientProduct NLADyadicWeightBudget
open NLAExponentialWeightCoefficientProgram NLAExponentialWeightApproximation
open scoped Classical

/-- Header-only relocation of the frozen computed budget/Taylor program. -/
theorem weightPreprocess_in_caller (before after : Program) (stop : Instruction)
    (cb : ℕ) (c0 : ℂ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hBase : initial.indices 15 = cb) (hInput : coefficientInput initial = c0) :
    ∃ (A k : ℕ) (final : MachineState), A = 2 ^ k ∧
      execute (embedProgram before weightPreprocessProgram after stop)
        (3 * k + 16 * (64 * A + 1) + 25) initial = some final ∧
      (embedProgram before weightPreprocessProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 44 ∧ final.indices 17 = A ∧ final.indices 16 = 64 * A + 1 ∧
      1 ≤ A ∧ coordinateBudget c0 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * coordinateBudget c0 ∧
      3 * k + 16 * (64 * A + 1) + 25 ≤ 1068 * A ∧
      (∀ i ≤ 64 * A, readComplexWord final.memory cb i = (weightPolynomial c0 (64 * A)).coeff i) ∧
      (∀ a, a < cb ∨ cb + 2 * (64 * A + 1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 9 ≤ i → i ≠ 16 → i ≠ 17 → final.indices i = initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨A, k, result, hPow, he, hh, hp, hA, hCount, hPos, hLower, hUpper, hCost, hv, hm, hi, hr⟩ :=
    weightPreprocessProgram_correct cb c0 source rfl hBase hInput
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨A, k, relocateState before.length result, hPow, ?_, ?_, ?_, hA, hCount,
    hPos, hLower, hUpper, hCost, ?_, hm, hi, hr⟩
  · have h := embedProgram_execute before weightPreprocessProgram after stop _ source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before weightPreprocessProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]
  · intro i hi
    exact Complex.ext (hv i hi).1 (hv i hi).2

/-- Place the computed Taylor table immediately after the supplied G table. -/
def allocationPrefix : Program := [
  .indexLiteral 8 2 1,
  .indexMul 15 19 8 2,
  .indexAdd 15 18 15 3]

def productAllocationTail : Program := [
  .indexMul 20 16 8 49,
  .indexAdd 20 15 20 50]

def productTail : Program := productAllocationTail ++ productProgram.map (relocateInstruction 50 .halt)

/-- All table placement, dyadic-budget selection, Taylor generation and naive
convolution are real instructions. No A, T table or product witness is input. -/
def weightedProductProgram : Program := embedProgram allocationPrefix weightPreprocessProgram
  productTail (.indexLiteral 8 2 48)

def productPrefix : Program := allocationPrefix ++
  weightPreprocessProgram.map (relocateInstruction 3 (.indexLiteral 8 2 48)) ++ productAllocationTail

theorem allocationPrefix_length : allocationPrefix.length = 3 := by decide

theorem productPrefix_length : productPrefix.length = 50 := by decide

theorem weightedProductProgram_length : weightedProductProgram.length = 106 := by decide

theorem weightedProduct_as_product :
    weightedProductProgram = embedProgram productPrefix productProgram [] .halt := by rfl

def tableAllocated (s : MachineState) : MachineState :=
  {s with pc := 3, indices := (Function.update (Function.update s.indices 8 2)
    15 (s.indices 18 + 2 * s.indices 19))}

def productAllocated (s : MachineState) : MachineState :=
  {s with pc := 50, indices := (Function.update (Function.update s.indices 8 2)
    20 (s.indices 15 + 2 * s.indices 16))}

theorem table_allocation_execute (s : MachineState) (hpc : s.pc = 0) :
    execute weightedProductProgram 3 s = some (tableAllocated s) := by
  simp [execute, step, weightedProductProgram, embedProgram, allocationPrefix, hpc,
    tableAllocated, Nat.mul_comm]

theorem product_allocation_execute (s : MachineState) (hpc : s.pc = 47) :
    execute weightedProductProgram 3 s = some (productAllocated s) := by
  simp [execute, step, weightedProductProgram, embedProgram, allocationPrefix, productTail,
    productAllocationTail, weightPreprocessProgram, budgetPrelude, budgetProgram,
    coefficientProgram, relocateInstruction, hpc, productAllocated, Nat.mul_comm]

def taylorBase (gb K : ℕ) : ℕ := gb + 2 * K

def objectiveBase (gb K A : ℕ) : ℕ := taylorBase gb K + 2 * (64 * A + 1)

def objectiveCount (K A : ℕ) : ℕ := K + 64 * A

/-- Complete ordinary-input objective construction. The original polynomial
is supplied, but neither A, its Taylor table, nor a product table is supplied.
The honest bound is for schoolbook multiplication, not fast multiplication. -/
theorem weightedProductProgram_correct (K gb : ℕ) (g : Polynomial ℂ) (c0 : ℂ)
    (initial : MachineState) (hDegree : g.natDegree < K) (hpc : initial.pc = 0)
    (hGb : initial.indices 18 = gb) (hCount : initial.indices 19 = K)
    (hInput : coefficientInput initial = c0)
    (hCoeffs : ∀ i < K, readComplexWord initial.memory gb i = g.coeff i) :
    ∃ (A k t : ℕ) (final : MachineState), A = 2 ^ k ∧
      execute weightedProductProgram t initial = some final ∧ Halted weightedProductProgram final ∧
      final.pc = 105 ∧ final.indices 17 = A ∧
      final.indices 15 = objectiveBase gb K A ∧ final.indices 16 = objectiveCount K A ∧
      1 ≤ A ∧ coordinateBudget c0 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * coordinateBudget c0 ∧
      t ≤ 1200 * (K * (64 * A + 1) + 1) ∧
      (∀ i < objectiveCount K A, readComplexWord final.memory (objectiveBase gb K A) i =
        (g * weightPolynomial c0 (64 * A)).coeff i) ∧
      (∀ a, a < taylorBase gb K ∨
        objectiveBase gb K A + 2 * objectiveCount K A ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 18 ≤ i → i ≠ 20 → final.indices i = initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = initial.registers i) := by
  have hKpos : 0 < K := by omega
  let allocated := tableAllocated initial
  have haBase : allocated.indices 15 = taylorBase gb K := by
    simp [allocated, tableAllocated, taylorBase, hGb, hCount]
  have haInput : coefficientInput allocated = c0 := hInput
  obtain ⟨A, k, selected, hPow, heTaylor, hAtTaylor, hpTaylor, hA, hL, hPos, hLower, hUpper,
      hTaylorCost, hTaylor, hTaylorMemory, hTaylorIndices, hTaylorRegisters⟩ :=
    weightPreprocess_in_caller allocationPrefix productTail (.indexLiteral 8 2 48)
      (taylorBase gb K) c0 allocated rfl haBase haInput
  change execute weightedProductProgram (3 * k + 16 * (64 * A + 1) + 25) allocated = some selected at heTaylor
  have hpSelected : selected.pc = 47 := by simpa only [allocationPrefix_length] using hpTaylor
  let ready := productAllocated selected
  have heAllocation : execute weightedProductProgram 3 selected = some ready :=
    product_allocation_execute selected hpSelected
  have hReadyMetadata (i : ℕ) (hi18 : 18 ≤ i) (hi20 : i ≠ 20) :
      ready.indices i = initial.indices i := by
    simp only [ready, productAllocated, Function.update_of_ne hi20,
      Function.update_of_ne (by omega : i ≠ 8)]
    rw [hTaylorIndices i (by omega) (by omega) (by omega)]
    simp only [allocated, tableAllocated]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hReadyK : ready.indices 19 = K := (hReadyMetadata 19 (by omega) (by omega)).trans hCount
  have hReadyGb : ready.indices 18 = gb := (hReadyMetadata 18 (by omega) (by omega)).trans hGb
  have hReadyTb : ready.indices 15 = taylorBase gb K := by
    simp only [ready, productAllocated, Function.update_of_ne (by decide : (15 : ℕ) ≠ 20),
      Function.update_of_ne (by decide : (15 : ℕ) ≠ 8)]
    exact (hTaylorIndices 15 (by omega) (by omega) (by omega)).trans haBase
  have hReadyL : ready.indices 16 = 64 * A + 1 := by
    simpa [ready, productAllocated] using hL
  have hReadyOb : ready.indices 20 = objectiveBase gb K A := by
    simp only [ready, productAllocated, Function.update_self]
    rw [(hTaylorIndices 15 (by omega) (by omega) (by omega)).trans haBase, hL]
    rfl
  have hReadyA : ready.indices 17 = A := by simpa [ready, productAllocated] using hA
  have hGNow : ∀ i < K, readComplexWord ready.memory gb i = g.coeff i := by
    intro i hi
    calc
      _ = readComplexWord initial.memory gb i := by
        apply Complex.ext
        · exact hTaylorMemory _ (Or.inl (by dsimp [taylorBase]; omega))
        · exact hTaylorMemory _ (Or.inl (by dsimp [taylorBase]; omega))
      _ = _ := hCoeffs i hi
  have hTNow : ∀ i < 64 * A + 1,
      readComplexWord ready.memory (taylorBase gb K) i = (weightPolynomial c0 (64 * A)).coeff i :=
    fun i hi => hTaylor i (by omega)
  have hProductCount : productCount K (64 * A + 1) = objectiveCount K A := by
    unfold productCount objectiveCount
    rw [ite_eq_right (by omega)]
    omega
  have hDisjointG : Disjoint
      (Set.Ico (objectiveBase gb K A) (objectiveBase gb K A + 2 * productCount K (64 * A + 1)))
      (Set.Ico gb (gb + 2 * K)) := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    change objectiveBase gb K A ≤ a ∧ a < _ at ha
    change gb ≤ a ∧ a < gb + 2 * K at hb
    dsimp [objectiveBase, taylorBase] at ha
    omega
  have hDisjointT : Disjoint
      (Set.Ico (objectiveBase gb K A) (objectiveBase gb K A + 2 * productCount K (64 * A + 1)))
      (Set.Ico (taylorBase gb K) (taylorBase gb K + 2 * (64 * A + 1))) := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    change objectiveBase gb K A ≤ a ∧ a < _ at ha
    change taylorBase gb K ≤ a ∧ a < taylorBase gb K + 2 * (64 * A + 1) at hb
    dsimp [objectiveBase] at ha
    omega
  obtain ⟨tp, final, heProduct, hProductCost, hAtProduct, hpProduct, hBaseProduct, hCountProduct,
      hValues, hProductIndices, hProductRegisters, hProductMemory⟩ :=
    productProgram_in_caller productPrefix [] .halt K (64 * A + 1) gb (taylorBase gb K)
      (objectiveBase gb K A) g.coeff (weightPolynomial c0 (64 * A)).coeff ready rfl
      hReadyK hReadyL hReadyGb hReadyTb hReadyOb hGNow hTNow hDisjointG hDisjointT
  rw [← weightedProduct_as_product] at heProduct hAtProduct
  have hAKL : A ≤ K * (64 * A + 1) := by
    have hLmul : 64 * A + 1 ≤ K * (64 * A + 1) := by
      simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right (64 * A + 1) hKpos
    omega
  refine ⟨A, k, 3 + (3 * k + 16 * (64 * A + 1) + 25) + 3 + tp, final, hPow,
    ?_, hAtProduct, ?_, ?_, hBaseProduct, hCountProduct.trans hProductCount,
    hPos, hLower, hUpper, ?_, ?_, ?_, ?_, ?_⟩
  · rw [execute_add, execute_add, execute_add, table_allocation_execute initial hpc,
      Option.bind_some, heTaylor, Option.bind_some, heAllocation, Option.bind_some]
    exact heProduct
  · simpa only [productPrefix_length] using hpProduct
  · exact (hProductIndices 17 (by omega)).trans hReadyA
  · nlinarith
  · intro i hi
    have h := hValues i (by simpa [hProductCount] using hi)
    rw [tablePolynomial_coefficients g K hDegree,
      tablePolynomial_coefficients (weightPolynomial c0 (64 * A)) (64 * A + 1)
        (by have := weightPolynomial_natDegree c0 (64 * A); omega)] at h
    exact h
  · intro a ha
    have hpOutside : a < objectiveBase gb K A ∨
        objectiveBase gb K A + 2 * productCount K (64 * A + 1) ≤ a := by
      rw [hProductCount]
      dsimp [objectiveBase] at *
      omega
    have htOutside : a < taylorBase gb K ∨ taylorBase gb K + 2 * (64 * A + 1) ≤ a := by
      dsimp [objectiveBase, objectiveCount] at *
      omega
    exact (hProductMemory a hpOutside).trans (hTaylorMemory a htOutside)
  · intro i hi18 hi20
    exact (hProductIndices i (by omega)).trans (hReadyMetadata i hi18 hi20)
  · intro i hi10
    exact (hProductRegisters i hi10).trans (hTaylorRegisters i hi10)

/-- The full computed constructor is a caller subroutine with unchanged
ordinary-memory and high-register guarantees. -/
theorem weightedProductProgram_in_caller (before after : Program) (stop : Instruction)
    (K gb : ℕ) (g : Polynomial ℂ) (c0 : ℂ) (initial : MachineState)
    (hDegree : g.natDegree < K) (hpc : initial.pc = before.length)
    (hGb : initial.indices 18 = gb) (hCount : initial.indices 19 = K)
    (hInput : coefficientInput initial = c0)
    (hCoeffs : ∀ i < K, readComplexWord initial.memory gb i = g.coeff i) :
    ∃ (A k t : ℕ) (final : MachineState), A = 2 ^ k ∧
      execute (embedProgram before weightedProductProgram after stop) t initial = some final ∧
      (embedProgram before weightedProductProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 105 ∧ final.indices 17 = A ∧
      final.indices 15 = objectiveBase gb K A ∧ final.indices 16 = objectiveCount K A ∧
      1 ≤ A ∧ coordinateBudget c0 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * coordinateBudget c0 ∧
      t ≤ 1200 * (K * (64 * A + 1) + 1) ∧
      (∀ i < objectiveCount K A, readComplexWord final.memory (objectiveBase gb K A) i =
        (g * weightPolynomial c0 (64 * A)).coeff i) ∧
      (∀ a, a < taylorBase gb K ∨
        objectiveBase gb K A + 2 * objectiveCount K A ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 18 ≤ i → i ≠ 20 → final.indices i = initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨A, k, t, result, hPow, he, hh, hp, hA, hBase, hCountOut,
      hPos, hLower, hUpper, hCost, hv, hm, hi, hr⟩ :=
    weightedProductProgram_correct K gb g c0 source hDegree rfl hGb hCount hInput hCoeffs
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨A, k, t, relocateState before.length result, hPow, ?_, ?_, ?_,
    hA, hBase, hCountOut, hPos, hLower, hUpper, hCost, hv, hm, hi, hr⟩
  · have h := embedProgram_execute before weightedProductProgram after stop t source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before weightedProductProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

/-- The actual output coefficient count is sufficient for its true product,
even for a zero input polynomial. -/
theorem objective_degree_lt_count (K A : ℕ) (g : Polynomial ℂ) (c0 : ℂ)
    (hDegree : g.natDegree < K) :
    (g * weightPolynomial c0 (64 * A)).natDegree < objectiveCount K A := by
  have h := weighted_product_natDegree g g.natDegree A c0 le_rfl
  dsimp [objectiveCount]
  omega

/-- A computed coordinate budget is enough for the source's true weighted
objective comparison; the close field approximation remains explicit. -/
theorem objective_true_weight_bounds (A : ℕ) (g : Polynomial ℂ) (c c0 z : ℂ)
    (hA : 1 ≤ A) (hBudget : coordinateBudget c0 ≤ (A : ℝ))
    (hClose : ‖c0 - c‖ ≤ 1 / 100) (hz : ‖z‖ ≤ 2) :
    ((99 / 100 : ℝ) * Real.exp (-1 / 50)) * ‖g.eval z * Complex.exp ((-c) * z)‖ ≤
      ‖(g * weightPolynomial c0 (64 * A)).eval z‖ ∧
    ‖(g * weightPolynomial c0 (64 * A)).eval z‖ ≤
      ((101 / 100 : ℝ) * Real.exp (1 / 50)) * ‖g.eval z * Complex.exp ((-c) * z)‖ := by
  apply weighted_product_bounds g A hA c c0 z _ hClose hz
  exact (Complex.norm_le_abs_re_add_abs_im c0).trans (by dsimp [coordinateBudget] at hBudget; linarith)

end NLAWeightedPolynomialPreprocess

end

/-! Actual fixed304-entry phase and node engine uses the source radius in row values and returns the unscaled parameter. -/

noncomputable section

namespace NLARadiusPhaseNodeMachine

set_option maxRecDepth 8192

open DeterministicSpectralRegularisation NLAScalarNodeAvoidance NLAScalarTrialSelector
open NLARealRegisterFrames

def phaseStop : Instruction := .copy 28 8 120
def preparationStop : Instruction := .indexLiteral 6 0 249
def selectionStop : Instruction := .mul 8 24 4 302

def phaseBridge : Program := [
  .copy 29 9 121,
  .mul 24 27 8 122,
  .mul 25 27 9 123,
  .indexLiteral 1 2 124,
  .indexMul 20 16 1 125,
  .indexAdd 20 15 20 126,
  .indexLiteral 1 0 127,
  .indexAdd 15 23 1 128,
  .indexAdd 16 24 1 129,
  .indexAdd 5 25 1 130,
  .indexAdd 0 26 1 131,
  .indexAdd 18 29 1 132,
  .indexAdd 19 30 1 133]

def preparationBridge : Program := [
  .indexAdd 1 26 6 250,
  .copy 14 26 251,
  .copy 24 28 252,
  .copy 25 29 253]

def finalSuffix : Program := [.mul 9 25 4 303, .halt]

def mappedPhase : Program := NLAOrdinaryPhaseMachine.phaseProgram.map (relocateInstruction 0 phaseStop)
def mappedPreparation : Program := NLAPolynomialNodePreparation.nodePreparationProgram.map
  (relocateInstruction 133 preparationStop)
def mappedSelection : Program := NLAGeneralTrialSelector.generalSelectorProgram.map
  (relocateInstruction 253 selectionStop)

def preparationPrefix : Program := mappedPhase ++ phaseBridge
def selectionPrefix : Program := preparationPrefix ++ mappedPreparation ++ preparationBridge
def combinedProgram : Program := selectionPrefix ++ mappedSelection ++ finalSuffix

def preparationContinuation : Program := preparationBridge ++ mappedSelection ++ finalSuffix
def phaseContinuation : Program := phaseBridge ++ mappedPreparation ++ preparationContinuation

theorem preparationPrefix_length : preparationPrefix.length = 133 := by decide
theorem selectionPrefix_length : selectionPrefix.length = 253 := by decide
theorem combinedProgram_length : combinedProgram.length = 304 := by decide

theorem program_as_phase : combinedProgram = embedProgram [] NLAOrdinaryPhaseMachine.phaseProgram
    phaseContinuation phaseStop := by decide
theorem program_as_preparation : combinedProgram = embedProgram preparationPrefix
    NLAPolynomialNodePreparation.nodePreparationProgram preparationContinuation preparationStop := by decide
theorem program_as_selection : combinedProgram = embedProgram selectionPrefix
    NLAGeneralTrialSelector.generalSelectorProgram finalSuffix selectionStop := by decide

theorem combinedProgram_index_writes : programIndexWritesBelow combinedProgram 23 := by
  unfold programIndexWritesBelow
  decide
theorem combinedProgram_real_writes : programRealWritesBelow combinedProgram 30 := by
  unfold programRealWritesBelow
  decide
theorem combinedProgram_keeps_budget : programKeepsIndex combinedProgram 17 := by
  unfold programKeepsIndex
  decide
theorem combinedProgram_keeps_c0_re : programKeepsReal combinedProgram 20 := by
  unfold programKeepsReal
  decide
theorem combinedProgram_keeps_c0_im : programKeepsReal combinedProgram 21 := by
  unfold programKeepsReal
  decide
theorem combinedProgram_keeps_denominator : programKeepsReal combinedProgram 26 := by
  unfold programKeepsReal
  decide
theorem combinedProgram_keeps_multiplier : programKeepsReal combinedProgram 27 := by
  unfold programKeepsReal
  decide

structure DataIndices (m nodes cbP Dp cbQ Dq : ℕ) (s : MachineState) : Prop where
  pBase : s.indices 23 = cbP
  pCount : s.indices 24 = Dp + 1
  nodeBase : s.indices 25 = nodes
  rowCount : s.indices 26 = m
  qBase : s.indices 29 = cbQ
  qCount : s.indices 30 = Dq + 1

theorem DataIndices.transfer {m nodes cbP Dp cbQ Dq : ℕ} {s u : MachineState}
    (h : DataIndices m nodes cbP Dp cbQ Dq s) (hi : ∀ r, 23 ≤ r → u.indices r = s.indices r) :
    DataIndices m nodes cbP Dp cbQ Dq u :=
  ⟨(hi 23 (by decide)).trans h.pBase, (hi 24 (by decide)).trans h.pCount,
    (hi 25 (by decide)).trans h.nodeBase, (hi 26 (by decide)).trans h.rowCount,
    (hi 29 (by decide)).trans h.qBase, (hi 30 (by decide)).trans h.qCount⟩

def preparationInput (s : MachineState) (Dg cbG m nodes cbP Dp cbQ Dq : ℕ) : MachineState :=
  let ix := Function.update s.indices 1 2
  let ix := Function.update ix 20 (NLAOrdinaryPhaseMachine.pointBase Dg cbG)
  let ix := Function.update ix 1 0
  let ix := Function.update ix 15 cbP
  let ix := Function.update ix 16 (Dp + 1)
  let ix := Function.update ix 5 nodes
  let ix := Function.update ix 0 m
  let ix := Function.update ix 18 cbQ
  let ix := Function.update ix 19 (Dq + 1)
  {s with
    pc := 133
    indices := ix
    registers := Function.update (Function.update (Function.update (Function.update
      s.registers 28 (s.registers 8)) 29 (s.registers 9))
      24 (s.registers 27 * s.registers 8)) 25 (s.registers 27 * s.registers 9)}

theorem phase_bridge_execute (s : MachineState) (Dg cbG m nodes cbP Dp cbQ Dq : ℕ)
    (hpc : s.pc = 119) (hBase : s.indices 15 = cbG) (hCount : s.indices 16 = Dg + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s) :
    execute combinedProgram 14 s = some (preparationInput s Dg cbG m nodes cbP Dp cbQ Dq) := by
  have h119 : combinedProgram[119]? = some (.copy 28 8 120) := by decide
  have h120 : combinedProgram[120]? = some (.copy 29 9 121) := by decide
  have h121 : combinedProgram[121]? = some (.mul 24 27 8 122) := by decide
  have h122 : combinedProgram[122]? = some (.mul 25 27 9 123) := by decide
  have h123 : combinedProgram[123]? = some (.indexLiteral 1 2 124) := by decide
  have h124 : combinedProgram[124]? = some (.indexMul 20 16 1 125) := by decide
  have h125 : combinedProgram[125]? = some (.indexAdd 20 15 20 126) := by decide
  have h126 : combinedProgram[126]? = some (.indexLiteral 1 0 127) := by decide
  have h127 : combinedProgram[127]? = some (.indexAdd 15 23 1 128) := by decide
  have h128 : combinedProgram[128]? = some (.indexAdd 16 24 1 129) := by decide
  have h129 : combinedProgram[129]? = some (.indexAdd 5 25 1 130) := by decide
  have h130 : combinedProgram[130]? = some (.indexAdd 0 26 1 131) := by decide
  have h131 : combinedProgram[131]? = some (.indexAdd 18 29 1 132) := by decide
  have h132 : combinedProgram[132]? = some (.indexAdd 19 30 1 133) := by decide
  simp [execute, step, hpc, h119, h120, h121, h122, h123, h124, h125, h126, h127, h128,
    h129, h130, h131, h132, hBase, hCount, hData.pBase, hData.pCount, hData.nodeBase, hData.rowCount,
    hData.qBase, hData.qCount, preparationInput, NLAOrdinaryPhaseMachine.pointBase,
    Nat.mul_comm, Function.update_idem]

def selectionInput (s : MachineState) (m : ℕ) (D : ℝ) : MachineState :=
  {s with
    pc := 253
    indices := Function.update (Function.update s.indices 6 0) 1 m
    registers := Function.update (Function.update (Function.update s.registers 14 D)
      24 (s.registers 28)) 25 (s.registers 29)}

theorem preparation_bridge_execute (s : MachineState) (m : ℕ) (D : ℝ)
    (hpc : s.pc = 248) (hm : s.indices 26 = m) (hD : s.registers 26 = D) :
    execute combinedProgram 5 s = some (selectionInput s m D) := by
  have h248 : combinedProgram[248]? = some (.indexLiteral 6 0 249) := by decide
  have h249 : combinedProgram[249]? = some (.indexAdd 1 26 6 250) := by decide
  have h250 : combinedProgram[250]? = some (.copy 14 26 251) := by decide
  have h251 : combinedProgram[251]? = some (.copy 24 28 252) := by decide
  have h252 : combinedProgram[252]? = some (.copy 25 29 253) := by decide
  simp [execute, step, hpc, h248, h249, h250, h251, h252, hm, hD, selectionInput]

def rescaledState (s : MachineState) : MachineState :=
  {s with
    pc := 303
    registers := Function.update (Function.update s.registers 8
      (s.registers 24 * s.registers 4)) 9 (s.registers 25 * s.registers 4)}

theorem rescale_execute (s : MachineState) (hpc : s.pc = 299) :
    execute combinedProgram 2 s = some (rescaledState s) := by
  have h299 : combinedProgram[299]? = some (.mul 8 24 4 302) := by decide
  have h302 : combinedProgram[302]? = some (.mul 9 25 4 303) := by decide
  simp [execute, step, hpc, h299, h302, rescaledState]

def phaseValue (s : MachineState) : ℂ := ⟨s.registers 24, s.registers 25⟩
def outputValue (s : MachineState) : ℂ := ⟨s.registers 8, s.registers 9⟩

def combinedWork (n m Dg Dp Dq : ℕ) : ℕ :=
  27000 * (Dg + 1) ^ 2 + (m * (14 * (Dp + 1) + 14 * (Dq + 1) + 60) + 32) +
    (16 + (2 * n + 1) * (22 * m + 7)) + 21

theorem preparationInput_data (s : MachineState) (Dg cbG m nodes cbP Dp cbQ Dq : ℕ)
    (h : DataIndices m nodes cbP Dp cbQ Dq s) :
    DataIndices m nodes cbP Dp cbQ Dq (preparationInput s Dg cbG m nodes cbP Dp cbQ Dq) :=
  h.transfer (by
    intro r hr
    simp only [preparationInput]
    repeat rw [Function.update_of_ne (by omega)])

theorem total_cost_bound (n m Dg Dp Dq tg tp ts : ℕ)
    (hG : tg ≤ 27000 * (Dg + 1) ^ 2)
    (hP : tp ≤ m * (14 * (Dp + 1) + 14 * (Dq + 1) + 60) + 32)
    (hS : ts ≤ 16 + (2 * n + 1) * (22 * m + 7)) :
    tg + 14 + tp + 5 + ts + 2 ≤ combinedWork n m Dg Dp Dq := by
  unfold combinedWork
  omega

/-- The complete coefficient-and-node-input contract. The phase polynomial
g may be an ordinary discriminant or a later Taylor-weighted polynomial.
There are no supplied samples, evaluated-node rows, or selection witnesses. -/
theorem combinedProgram_correct (n m Dg Dp Dq cbG cbP cbQ nodes : ℕ)
    (g p q : Polynomial ℂ) (ξ : ℕ → ℂ) (h D r : ℝ) (s : MachineState)
    (hm : m ≤ n) (hD : 1 ≤ D) (hSpacing : 4 * (n : ℝ) ≤ D)
    (hGdegree : g.natDegree ≤ Dg) (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hh : 0 < h) (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ cbG) (hPTop : cbP + 2 * (Dp + 1) ≤ cbG)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ cbG) (hNodeTop : nodes + 2 * m ≤ cbG)
    (hpc : s.pc = 0) (hGBase : s.indices 15 = cbG) (hGCount : s.indices 16 = Dg + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s)
    (hRadius : s.registers 10 = h) (hDenominator : s.registers 26 = D)
    (hMultiplier : s.registers 27 = r)
    (hGCoeffs : ∀ k ≤ Dg, s.memory (cbG + 2 * k) = (g.coeff k).re ∧
      s.memory (cbG + 2 * k + 1) = (g.coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u j, execute combinedProgram t s = some u ∧ Halted combinedProgram u ∧ u.pc = 303 ∧
      t ≤ combinedWork n m Dg Dp Dq ∧ j ≤ 2 * n ∧ u.indices 3 = j ∧
      u.registers 4 = trialScale D j ∧ ‖phaseValue u‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' Metric.sphere 0 h) ≤
        ‖g.eval (phaseValue u)‖ ∧ outputValue u = phaseValue u * (trialScale D j : ℂ) ∧
      (∀ i < m, ‖p.eval (ξ i)‖ / (10 * D) ≤
        ‖(p - Polynomial.C ((r : ℂ) * outputValue u) * q).eval (ξ i)‖) ∧
      (∀ addr, 4 * m ≤ addr →
        (addr < NLAOrdinaryPhaseMachine.pointBase Dg cbG ∨
          NLAOrdinaryPhaseMachine.pointBase Dg cbG +
            4 * (NLAOrdinaryPhaseMachine.sampleCount Dg + m) ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ r, 23 ≤ r → u.indices r = s.indices r) ∧ u.indices 17 = s.indices 17 ∧
      (∀ k, 30 ≤ k → u.registers k = s.registers k) ∧
      u.registers 20 = s.registers 20 ∧ u.registers 21 = s.registers 21 ∧
      u.registers 26 = s.registers 26 ∧ u.registers 27 = s.registers 27 := by
  obtain ⟨tg, a, hPhase, hPhaseStop, hApc, hPhaseCost, hNorm, hNear, hPhaseOut, hAi, hAr⟩ :=
    NLAOrdinaryPhaseMachine.phaseProgram_in_caller [] phaseContinuation phaseStop s g Dg cbG h
      hGdegree hh hpc hGBase hGCount hRadius hGCoeffs
  rw [← program_as_phase] at hPhase
  have hApc' : a.pc = 119 := by simpa using hApc
  have hDataA := hData.transfer (fun r hr => hAi r (by omega))
  have hAGBase : a.indices 15 = cbG := (hAi 15 (by decide)).trans hGBase
  have hAGCount : a.indices 16 = Dg + 1 := (hAi 16 (by decide)).trans hGCount
  have hMultiplierA : a.registers 27 = r := (hAr 27 (by decide)).trans hMultiplier
  let t₀ := NLAOrdinaryPhaseMachine.outputValue a
  let b := preparationInput a Dg cbG m nodes cbP Dp cbQ Dq
  have hAB := phase_bridge_execute a Dg cbG m nodes cbP Dp cbQ Dq hApc' hAGBase hAGCount hDataA
  have hDataB := preparationInput_data a Dg cbG m nodes cbP Dp cbQ Dq hDataA
  have hPWordsB : ∀ k ≤ Dp, b.memory (cbP + 2 * k) = (p.coeff k).re ∧
      b.memory (cbP + 2 * k + 1) = (p.coeff k).im := by
    intro k hk
    exact ⟨(hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hPCoeffs k hk).1,
      (hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hPCoeffs k hk).2⟩
  have hQWordsB : ∀ k ≤ Dq, b.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      b.memory (cbQ + 2 * k + 1) = (q.coeff k).im := by
    intro k hk
    exact ⟨(hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hQCoeffs k hk).1,
      (hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hQCoeffs k hk).2⟩
  have hNodesB : ∀ i < m, b.memory (nodes + 2 * i) = (ξ i).re ∧
      b.memory (nodes + 2 * i + 1) = (ξ i).im := by
    intro i hi
    exact ⟨(hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hNodeWords i hi).1,
      (hPhaseOut _ (Or.inl (by unfold NLAOrdinaryPhaseMachine.pointBase; omega))).trans (hNodeWords i hi).2⟩
  obtain ⟨tp, c, hPrep, hPrepStop, hCpc, hPrepCost, hRows, hPrepOut, hCi, hCr⟩ :=
    NLAPolynomialNodePreparation.nodePreparationProgram_in_caller preparationPrefix preparationContinuation
      preparationStop m nodes cbP cbQ (NLAOrdinaryPhaseMachine.pointBase Dg cbG) Dp Dq p q ξ ((r : ℂ) * t₀) b
      hPdegree hQdegree (by unfold NLAOrdinaryPhaseMachine.pointBase; omega)
      (by unfold NLAOrdinaryPhaseMachine.pointBase; omega)
      (by unfold NLAOrdinaryPhaseMachine.pointBase; omega)
      (by unfold NLAOrdinaryPhaseMachine.pointBase; omega)
      (by simp [b, preparationInput, preparationPrefix_length])
      (by simp [b, preparationInput]) (by simp [b, preparationInput])
      (by simp [b, preparationInput]) (by simp [b, preparationInput])
      (by simp [b, preparationInput]) (by simp [b, preparationInput])
      (by simp [b, preparationInput])
      (by simp [b, preparationInput, t₀, NLAOrdinaryPhaseMachine.outputValue, hMultiplierA,
        Complex.mul_re, Complex.mul_im])
      (by simp [b, preparationInput, t₀, NLAOrdinaryPhaseMachine.outputValue, hMultiplierA,
        Complex.mul_re, Complex.mul_im])
      hPWordsB hQWordsB hNodesB
  rw [← program_as_preparation] at hPrep
  have hCpc' : c.pc = 248 := by simpa only [preparationPrefix_length] using hCpc
  have hDataC := hDataB.transfer hCi
  have hDWordC : c.registers 26 = D :=
    (hCr 26 (by decide)).trans ((hAr 26 (by decide)).trans hDenominator)
  let d := selectionInput c m D
  have hCD := preparation_bridge_execute c m D hCpc' hDataC.rowCount hDWordC
  obtain ⟨ts, e, j, hSelect, hSelectStop, hEpc, hSelectCost, hj, hIndex, hScale, hMem, hGood, hEi, hEr⟩ :=
    NLAGeneralTrialSelector.general_selector_in_caller selectionPrefix finalSuffix selectionStop
      n m hm D hD hSpacing (fun i => p.eval (ξ i)) (fun i => ((r : ℂ) * t₀) * q.eval (ξ i)) hNonzero d
      (by simp [d, selectionInput, selectionPrefix_length]) (by simp [d, selectionInput])
      (by simp [d, selectionInput]) hRows
  rw [← program_as_selection] at hSelect
  have hEpc' : e.pc = 299 := by simpa only [selectionPrefix_length] using hEpc
  have h24 : e.registers 24 = t₀.re := by
    simpa [d, selectionInput, b, preparationInput, t₀, NLAOrdinaryPhaseMachine.outputValue] using
      (hEr 24 (by decide)).trans (hCr 28 (by decide))
  have h25 : e.registers 25 = t₀.im := by
    simpa [d, selectionInput, b, preparationInput, t₀, NLAOrdinaryPhaseMachine.outputValue] using
      (hEr 25 (by decide)).trans (hCr 29 (by decide))
  have hFinalPhase : phaseValue (rescaledState e) = t₀ := by
    apply Complex.ext <;> simp [phaseValue, rescaledState, h24, h25]
  have hFinalOutput : outputValue (rescaledState e) = t₀ * (trialScale D j : ℂ) := by
    apply Complex.ext <;> simp [outputValue, rescaledState, h24, h25, hScale, Complex.mul_re, Complex.mul_im]
  have h1 := NLAScalarTrialSelector.execute_trans _ tg 14 s a b hPhase hAB
  have h2 := NLAScalarTrialSelector.execute_trans _ (tg + 14) tp s b c h1 hPrep
  have h3 := NLAScalarTrialSelector.execute_trans _ (tg + 14 + tp) 5 s c d h2 hCD
  have h4 := NLAScalarTrialSelector.execute_trans _ (tg + 14 + tp + 5) ts s d e h3 hSelect
  have hAll := NLAScalarTrialSelector.execute_trans _ (tg + 14 + tp + 5 + ts) 2 s e
    (rescaledState e) h4 (rescale_execute e hEpc')
  refine ⟨_, rescaledState e, j, hAll, ?_, rfl,
    total_cost_bound n m Dg Dp Dq tg tp ts hPhaseCost hPrepCost hSelectCost, hj,
    hIndex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h303 : combinedProgram[303]? = some .halt := by decide
    exact h303
  · simpa [rescaledState] using hScale
  · simpa only [hFinalPhase] using hNorm
  · simpa only [hFinalPhase] using hNear
  · simpa only [hFinalPhase] using hFinalOutput
  · intro i hi
    have hPoly : (p - Polynomial.C ((r : ℂ) * outputValue (rescaledState e)) * q).eval (ξ i) =
        trialValue D j (p.eval (ξ i)) (((r : ℂ) * t₀) * q.eval (ξ i)) := by
      rw [hFinalOutput]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, trialValue]
      ring
    rw [hPoly]
    exact hGood i hi
  · intro addr hLow hOutside
    change e.memory addr = s.memory addr
    rw [hMem]
    change c.memory addr = s.memory addr
    rw [hPrepOut addr hLow (by omega)]
    change a.memory addr = s.memory addr
    apply hPhaseOut
    rcases hOutside with hOutside | hOutside
    · exact Or.inl hOutside
    · exact Or.inr (by unfold NLAOrdinaryPhaseMachine.valueBase; omega)
  · exact execute_keeps_large_indices combinedProgram 23 _ s _ combinedProgram_index_writes hAll
  · exact execute_keeps_index combinedProgram 17 _ s _ combinedProgram_keeps_budget hAll
  · exact execute_keeps_large_reals combinedProgram 30 _ s _ combinedProgram_real_writes hAll
  · exact execute_keeps_real combinedProgram 20 _ s _ combinedProgram_keeps_c0_re hAll
  · exact execute_keeps_real combinedProgram 21 _ s _ combinedProgram_keeps_c0_im hAll
  · exact execute_keeps_real combinedProgram 26 _ s _ combinedProgram_keeps_denominator hAll
  · exact execute_keeps_real combinedProgram 27 _ s _ combinedProgram_keeps_multiplier hAll

theorem combinedProgram_in_caller (before after : Program) (stop : Instruction)
    (n m Dg Dp Dq cbG cbP cbQ nodes : ℕ) (g p q : Polynomial ℂ) (ξ : ℕ → ℂ)
    (h D r : ℝ) (s : MachineState) (hm : m ≤ n) (hD : 1 ≤ D) (hSpacing : 4 * (n : ℝ) ≤ D)
    (hGdegree : g.natDegree ≤ Dg) (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hh : 0 < h) (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ cbG) (hPTop : cbP + 2 * (Dp + 1) ≤ cbG)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ cbG) (hNodeTop : nodes + 2 * m ≤ cbG)
    (hpc : s.pc = before.length) (hGBase : s.indices 15 = cbG) (hGCount : s.indices 16 = Dg + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s)
    (hRadius : s.registers 10 = h) (hDenominator : s.registers 26 = D)
    (hMultiplier : s.registers 27 = r)
    (hGCoeffs : ∀ k ≤ Dg, s.memory (cbG + 2 * k) = (g.coeff k).re ∧
      s.memory (cbG + 2 * k + 1) = (g.coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u j, execute (embedProgram before combinedProgram after stop) t s = some u ∧
      (embedProgram before combinedProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 303 ∧ t ≤ combinedWork n m Dg Dp Dq ∧ j ≤ 2 * n ∧
      u.indices 3 = j ∧ u.registers 4 = trialScale D j ∧ ‖phaseValue u‖ = h ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖g.eval z‖) '' Metric.sphere 0 h) ≤
        ‖g.eval (phaseValue u)‖ ∧ outputValue u = phaseValue u * (trialScale D j : ℂ) ∧
      (∀ i < m, ‖p.eval (ξ i)‖ / (10 * D) ≤
        ‖(p - Polynomial.C ((r : ℂ) * outputValue u) * q).eval (ξ i)‖) ∧
      (∀ addr, 4 * m ≤ addr →
        (addr < NLAOrdinaryPhaseMachine.pointBase Dg cbG ∨
          NLAOrdinaryPhaseMachine.pointBase Dg cbG +
            4 * (NLAOrdinaryPhaseMachine.sampleCount Dg + m) ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ r, 23 ≤ r → u.indices r = s.indices r) ∧ u.indices 17 = s.indices 17 ∧
      (∀ k, 30 ≤ k → u.registers k = s.registers k) ∧
      u.registers 20 = s.registers 20 ∧ u.registers 21 = s.registers 21 ∧
      u.registers 26 = s.registers 26 ∧ u.registers 27 = s.registers 27 := by
  have hData0 : DataIndices m nodes cbP Dp cbQ Dq {s with pc := 0} :=
    hData.transfer (by intros; rfl)
  obtain ⟨t, u, j, he, hh', hp, ht, hj, hIndex, hScale, hNorm, hNear, hOutput, hGood,
      hMem, hI, hA, hR, hCRe, hCIm, hDKeep, hMultiplierKeep⟩ :=
    combinedProgram_correct n m Dg Dp Dq cbG cbP cbQ nodes g p q ξ h D r {s with pc := 0}
      hm hD hSpacing hGdegree hPdegree hQdegree hh hNonzero hClear hPTop hQTop hNodeTop
      rfl hGBase hGCount hData0 hRadius hDenominator hMultiplier hGCoeffs hPCoeffs hQCoeffs hNodeWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before combinedProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  exact ⟨t, relocateState before.length u, j, hRun,
    embedProgram_halt_target before combinedProgram after stop u hh', congrArg (before.length + ·) hp,
    ht, hj, hIndex, hScale, hNorm, hNear, hOutput, hGood, hMem, hI, hA, hR, hCRe, hCIm,
    hDKeep, hMultiplierKeep⟩

end NLARadiusPhaseNodeMachine

end

/-! Actual fixed315-entry weighted trial constructor with true exponential objective and all node bounds. -/

noncomputable section

namespace NLAWeightedPhaseNodeMachine

set_option maxRecDepth 8192

open DeterministicSpectralRegularisation NLAScalarNodeAvoidance
open NLARadiusPhaseNodeMachine NLAWeightedPhaseTrials
open Set Metric

theorem all_trials_retain_supremum (n J : ℕ) (hn : 2 ≤ n) (hJ : 0 < J)
    (P : Polynomial ℂ) (hDegree : P.natDegree ≤ J) (z₀ : ℂ) (hz₀ : ‖z₀‖ = 1)
    (hNear : (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖P.eval z‖) '' sphere 0 1) ≤ ‖P.eval z₀‖) :
    ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℂ, ‖w‖ = 1 →
      (977 / 1000 : ℝ) * ‖P.eval w‖ ≤ ‖P.eval (weightedTrial n J z₀ j)‖ := by
  obtain ⟨z, hz, hMax⟩ := NLACirclePhaseSampling.exists_polynomial_circle_max P 1 (by norm_num)
  let S : Set ℝ := (fun w : ℂ => ‖P.eval w‖) '' sphere 0 1
  let M := ‖P.eval z‖
  have hMember : M ∈ S := ⟨z, by simpa [mem_sphere, dist_zero_right] using hz, rfl⟩
  have hUpper : ∀ x ∈ S, x ≤ M := by
    rintro x ⟨w, hw, rfl⟩
    exact hMax w (by simpa [mem_sphere, dist_zero_right] using hw)
  have hLeSup : M ≤ sSup S := le_csSup ⟨M, hUpper⟩ hMember
  have hInitial : (49 / 50 : ℝ) * M ≤ ‖P.eval z₀‖ :=
    (mul_le_mul_of_nonneg_left hLeSup (by norm_num)).trans hNear
  have hTrial := all_trials_retain n J hn hJ P hDegree M (norm_nonneg _) hMax z₀ hz₀ hInitial
  intro j hj w hw
  exact (mul_le_mul_of_nonneg_left (hMax w hw) (by norm_num)).trans (hTrial j hj)

def setupPrefix : Program := [
  .indexLiteral 1 2 1,
  .indexMul 28 27 1 2,
  .indexLiteral 1 64 3,
  .indexMul 1 17 1 4,
  .indexAdd 28 28 1 5,
  .indexToReal 26 27 6,
  .indexToReal 14 28 7,
  .mul 26 26 14 8,
  .literal 14 1000 9,
  .mul 26 26 14 10,
  .literal 10 1 11]

def weightedProgram : Program := embedProgram setupPrefix combinedProgram [] .halt

theorem setupPrefix_length : setupPrefix.length = 11 := by decide
theorem weightedProgram_length : weightedProgram.length = 315 := by decide

def setupState (s : MachineState) (n A : ℕ) : MachineState :=
  let ix := Function.update s.indices 1 2
  let ix := Function.update ix 28 (n * 2)
  let ix := Function.update ix 1 64
  let ix := Function.update ix 1 (A * 64)
  let ix := Function.update ix 28 (n * 2 + A * 64)
  let re := Function.update s.registers 26 (n : ℝ)
  let re := Function.update re 14 ((n * 2 + A * 64 : ℕ) : ℝ)
  let re := Function.update re 26 ((n : ℝ) * ((n * 2 + A * 64 : ℕ) : ℝ))
  let re := Function.update re 14 1000
  let re := Function.update re 26 (((n : ℝ) * ((n * 2 + A * 64 : ℕ) : ℝ)) * 1000)
  {s with pc := 11, indices := ix, registers := Function.update re 10 1}

theorem setup_execute (s : MachineState) (n A : ℕ) (hpc : s.pc = 0)
    (hn : s.indices 27 = n) (hA : s.indices 17 = A) :
    execute weightedProgram 11 s = some (setupState s n A) := by
  simp [execute, step, weightedProgram, embedProgram, setupPrefix,
    hpc, hn, hA, setupState, Function.update_idem]

theorem setupState_denominator (s : MachineState) (n A : ℕ) :
    (setupState s n A).registers 26 = weightedDenominator n (2 * n + 64 * A) := by
  simp only [setupState, Function.update_of_ne (by decide : 26 ≠ 10), Function.update_self]
  simp only [weightedDenominator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem setupState_J (s : MachineState) (n A : ℕ) :
    (setupState s n A).indices 28 = 2 * n + 64 * A := by
  simp [setupState, Nat.mul_comm]

theorem setupState_data (s : MachineState) (n A m nodes cbP Dp cbQ Dq : ℕ)
    (h : DataIndices m nodes cbP Dp cbQ Dq s) :
    DataIndices m nodes cbP Dp cbQ Dq (setupState s n A) := by
  constructor
  · simpa [setupState] using h.pBase
  · simpa [setupState] using h.pCount
  · simpa [setupState] using h.nodeBase
  · simpa [setupState] using h.rowCount
  · simpa [setupState] using h.qBase
  · simpa [setupState] using h.qCount

/-- The fixed315-entry program computes J and its trial denominator, then
selects a unit phase and a safe radial trial from raw coefficients and nodes.
The radius multiplier r is applied to node values, not to the returned z. -/
theorem weightedProgram_correct (n A m DP Dp Dq cbPobj cbP cbQ nodes : ℕ)
    (P p q : Polynomial ℂ) (ξ : ℕ → ℂ) (r : ℝ) (s : MachineState)
    (hn : 2 ≤ n) (hm : m ≤ n) (hDegree : DP ≤ 2 * n + 64 * A)
    (hPobjDegree : P.natDegree ≤ DP) (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ cbPobj) (hPTop : cbP + 2 * (Dp + 1) ≤ cbPobj)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ cbPobj) (hNodeTop : nodes + 2 * m ≤ cbPobj)
    (hpc : s.pc = 0) (hN : s.indices 27 = n) (hA : s.indices 17 = A)
    (hBase : s.indices 15 = cbPobj) (hCount : s.indices 16 = DP + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s) (hMultiplier : s.registers 27 = r)
    (hObjective : ∀ k ≤ DP, s.memory (cbPobj + 2 * k) = (P.coeff k).re ∧
      s.memory (cbPobj + 2 * k + 1) = (P.coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u j, execute weightedProgram t s = some u ∧ Halted weightedProgram u ∧ u.pc = 314 ∧
      t ≤ 11 + combinedWork n m DP Dp Dq ∧ j ≤ 2 * n ∧ u.indices 3 = j ∧
      u.indices 28 = 2 * n + 64 * A ∧
      u.registers 4 = trialScale (weightedDenominator n (2 * n + 64 * A)) j ∧
      u.registers 26 = weightedDenominator n (2 * n + 64 * A) ∧ ‖phaseValue u‖ = 1 ∧
      (49 / 50 : ℝ) * sSup ((fun z : ℂ => ‖P.eval z‖) '' sphere 0 1) ≤ ‖P.eval (phaseValue u)‖ ∧
      outputValue u = weightedTrial n (2 * n + 64 * A) (phaseValue u) j ∧
      (1 ≤ ‖outputValue u‖ ∧ ‖outputValue u‖ ≤ 1 + 1 / (500 * ((2 * n + 64 * A : ℕ) : ℝ))) ∧
      (∀ w : ℂ, ‖w‖ = 1 → (977 / 1000 : ℝ) * ‖P.eval w‖ ≤ ‖P.eval (outputValue u)‖) ∧
      (∀ i < m, ‖p.eval (ξ i)‖ / (65536 * (n : ℝ) * ((2 * n + 64 * A : ℕ) : ℝ)) ≤
        ‖(p - Polynomial.C ((r : ℂ) * outputValue u) * q).eval (ξ i)‖) ∧
      (∀ addr, 4 * m ≤ addr →
        (addr < NLAOrdinaryPhaseMachine.pointBase DP cbPobj ∨
          NLAOrdinaryPhaseMachine.pointBase DP cbPobj +
            4 * (NLAOrdinaryPhaseMachine.sampleCount DP + m) ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ k, 23 ≤ k → k ≠ 28 → u.indices k = s.indices k) ∧ u.indices 17 = s.indices 17 ∧
      (∀ k, 30 ≤ k → u.registers k = s.registers k) ∧
      u.registers 20 = s.registers 20 ∧ u.registers 21 = s.registers 21 ∧
      u.registers 27 = s.registers 27 := by
  let J := 2 * n + 64 * A
  have hJ : 0 < J := by dsimp [J]; omega
  let v := setupState s n A
  have hPrefix := setup_execute s n A hpc hN hA
  have hDataV := setupState_data s n A m nodes cbP Dp cbQ Dq hData
  obtain ⟨t, u, j, hRun, hStop, hp, ht, hj, hIndex, hScale, hNorm, hNear, hOutput, hGood,
      hMem, hI, hAKeep, hR, hCRe, hCIm, hDKeep, hMultiplierKeep⟩ :=
    combinedProgram_in_caller setupPrefix [] .halt n m DP Dp Dq cbPobj cbP cbQ nodes P p q ξ 1
      (weightedDenominator n J) r v hm (denominator_bounds n J hn hJ).1 (denominator_bounds n J hn hJ).2
      hPobjDegree hPdegree hQdegree (by norm_num) hNonzero hClear hPTop hQTop hNodeTop
      (by simp [v, setupState, setupPrefix_length])
      (by simpa [v, setupState] using hBase) (by simpa [v, setupState] using hCount) hDataV
      (by simp [v, setupState]) (setupState_denominator s n A)
      (by simpa [v, setupState] using hMultiplier) hObjective hPCoeffs hQCoeffs hNodeWords
  change execute weightedProgram t v = some u at hRun
  change Halted weightedProgram u at hStop
  have hAll := NLAScalarTrialSelector.execute_trans _ 11 t s v u hPrefix hRun
  have hTrial : outputValue u = weightedTrial n J (phaseValue u) j := hOutput
  have hBounds := trial_offset_bounds n J j hn hJ hj
  have hNormTrial := (trial_norm_and_distance n J j hn hJ (phaseValue u) hNorm).1
  have hRetention := all_trials_retain_supremum n J hn hJ P (hPobjDegree.trans hDegree)
    (phaseValue u) hNorm hNear j hj
  have hnPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hJPos : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨11 + t, u, j, hAll, hStop, ?_, Nat.add_le_add_left ht 11, hj, hIndex, ?_, hScale,
    hDKeep.trans (setupState_denominator s n A), hNorm, hNear, hTrial, ?_, ?_, ?_, hMem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [setupPrefix_length] using hp
  · exact (hI 28 (by decide)).trans (setupState_J s n A)
  · rw [hTrial, hNormTrial]
    constructor <;> linarith [hBounds.1, hBounds.2]
  · simpa only [hTrial] using hRetention
  · intro i hi
    have hDen : 10 * weightedDenominator n J ≤ 65536 * (n : ℝ) * (J : ℝ) := by
      unfold weightedDenominator
      nlinarith only [mul_pos hnPos hJPos]
    exact (div_le_div_of_nonneg_left (norm_nonneg _)
      (by unfold weightedDenominator; positivity : 0 < 10 * weightedDenominator n J) hDen).trans
      (hGood i hi)
  · intro k hk hk28
    simpa [v, setupState, Function.update_of_ne (by omega : k ≠ 1),
      Function.update_of_ne hk28] using hI k hk
  · simpa [v, setupState] using hAKeep
  · intro k hk
    simpa [v, setupState, Function.update_of_ne (by omega : k ≠ 26),
      Function.update_of_ne (by omega : k ≠ 14), Function.update_of_ne (by omega : k ≠ 10)] using hR k hk
  · simpa [v, setupState] using hCRe
  · simpa [v, setupState] using hCIm
  · simpa [v, setupState] using hMultiplierKeep

/-- The source-facing weighted output, including exact selected field words,
all mathematical guarantees, and the memory/metadata frame for composition. -/
structure WeightedOutcome (n A m DP Dp Dq cbPobj cbP cbQ nodes : ℕ)
    (g p q : Polynomial ℂ) (ξ : ℕ → ℂ) (c : ℂ) (r : ℝ)
    (initial final : MachineState) : Prop where
  trial : final.indices 3 ≤ 2 * n
  budget : final.indices 17 = A
  degreeBudget : final.indices 28 = 2 * n + 64 * A
  scale : final.registers 4 = trialScale (weightedDenominator n (2 * n + 64 * A)) (final.indices 3)
  denominator : final.registers 26 = weightedDenominator n (2 * n + 64 * A)
  phaseNorm : ‖phaseValue final‖ = 1
  selected : outputValue final = weightedTrial n (2 * n + 64 * A) (phaseValue final) (final.indices 3)
  outputNorm : 1 ≤ ‖outputValue final‖ ∧
    ‖outputValue final‖ ≤ 1 + 1 / (500 * ((2 * n + 64 * A : ℕ) : ℝ))
  retention : ∀ w : ℂ, ‖w‖ = 1 →
    (9 / 10 : ℝ) * ‖g.eval w * Complex.exp ((-c) * w)‖ ≤
      ‖g.eval (outputValue final) * Complex.exp ((-c) * outputValue final)‖
  nodesSafe : ∀ i < m, ‖p.eval (ξ i)‖ / (65536 * (n : ℝ) * ((2 * n + 64 * A : ℕ) : ℝ)) ≤
    ‖(p - Polynomial.C ((r : ℂ) * outputValue final) * q).eval (ξ i)‖
  memory : ∀ addr, 4 * m ≤ addr →
    (addr < NLAOrdinaryPhaseMachine.pointBase DP cbPobj ∨
      NLAOrdinaryPhaseMachine.pointBase DP cbPobj +
        4 * (NLAOrdinaryPhaseMachine.sampleCount DP + m) ≤ addr) → final.memory addr = initial.memory addr
  metadata : ∀ k, 23 ≤ k → k ≠ 28 → final.indices k = initial.indices k
  highRegisters : ∀ k, 30 ≤ k → final.registers k = initial.registers k
  c0re : final.registers 20 = initial.registers 20
  c0im : final.registers 21 = initial.registers 21
  multiplier : final.registers 27 = initial.registers 27

/-- Once actual Taylor-product coefficients are present, the executed
program returns the source's TRUE exponential objective, not only its proxy. -/
theorem weightedProgram_true_objective (n A m DP Dp Dq cbPobj cbP cbQ nodes : ℕ)
    (g p q : Polynomial ℂ) (ξ : ℕ → ℂ) (c c0 : ℂ) (r : ℝ) (s : MachineState)
    (hn : 2 ≤ n) (hm : m ≤ n) (hDegree : DP ≤ 2 * n + 64 * A)
    (hPobjDegree : (g * NLAExponentialWeightApproximation.weightPolynomial c0 (64 * A)).natDegree ≤ DP)
    (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hBudget : 1 + |c0.re| + |c0.im| ≤ (A : ℝ)) (hClose : ‖c0 - c‖ ≤ 1 / 100)
    (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ cbPobj) (hPTop : cbP + 2 * (Dp + 1) ≤ cbPobj)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ cbPobj) (hNodeTop : nodes + 2 * m ≤ cbPobj)
    (hpc : s.pc = 0) (hN : s.indices 27 = n) (hA : s.indices 17 = A)
    (hBase : s.indices 15 = cbPobj) (hCount : s.indices 16 = DP + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s) (hMultiplier : s.registers 27 = r)
    (hObjective : ∀ k ≤ DP, s.memory (cbPobj + 2 * k) =
        ((g * NLAExponentialWeightApproximation.weightPolynomial c0 (64 * A)).coeff k).re ∧
      s.memory (cbPobj + 2 * k + 1) =
        ((g * NLAExponentialWeightApproximation.weightPolynomial c0 (64 * A)).coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u, execute weightedProgram t s = some u ∧ Halted weightedProgram u ∧ u.pc = 314 ∧
      t ≤ 11 + combinedWork n m DP Dp Dq ∧
      WeightedOutcome n A m DP Dp Dq cbPobj cbP cbQ nodes g p q ξ c r s u := by
  obtain ⟨t, u, j, he, hh, hp, ht, hj, hIndex, hJ, hScale, hDen, hNorm, _hNear, hTrial,
      hNormOut, hRetain, hGood, hMem, hI, hAKeep, hR, hCRe, hCIm, hMult⟩ :=
    weightedProgram_correct n A m DP Dp Dq cbPobj cbP cbQ nodes
      (g * NLAExponentialWeightApproximation.weightPolynomial c0 (64 * A)) p q ξ r s
      hn hm hDegree hPobjDegree hPdegree hQdegree hNonzero hClear hPTop hQTop hNodeTop
      hpc hN hA hBase hCount hData hMultiplier hObjective hPCoeffs hQCoeffs hNodeWords
  have hBudgetBounds := NLAExponentialWeightApproximation.coordinate_budget_bounds A c0 hBudget
  have hJpos : (0 : ℝ) < ((2 * n + 64 * A : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * n + 64 * A by omega)
  have hOutTwo : ‖outputValue u‖ ≤ 2 := by
    have hJone : (1 : ℝ) ≤ ((2 * n + 64 * A : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * n + 64 * A by omega)
    have hFrac : 1 / (500 * ((2 * n + 64 * A : ℕ) : ℝ)) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      linarith
    linarith [hNormOut.2]
  refine ⟨t, u, he, hh, hp, ht, ?_⟩
  refine ⟨by simpa [hIndex] using hj, hAKeep.trans hA, hJ, ?_, hDen, hNorm, ?_, hNormOut,
    ?_, hGood, hMem, hI, hR, hCRe, hCIm, hMult⟩
  · simpa only [hIndex] using hScale
  · simpa only [hIndex] using hTrial
  · intro w hw
    exact NLAExponentialWeightApproximation.weighted_retention_of_polynomial_retention
      g A hBudgetBounds.1 c c0 (outputValue u) w hBudgetBounds.2 hClose hOutTwo (by rw [hw]; norm_num)
      (hRetain w hw)

theorem weightedProgram_true_objective_in_caller (before after : Program) (stop : Instruction)
    (n A m DP Dp Dq cbPobj cbP cbQ nodes : ℕ)
    (g p q : Polynomial ℂ) (ξ : ℕ → ℂ) (c c0 : ℂ) (r : ℝ) (s : MachineState)
    (hn : 2 ≤ n) (hm : m ≤ n) (hDegree : DP ≤ 2 * n + 64 * A)
    (hPobjDegree : (g * NLAExponentialWeightApproximation.weightPolynomial c0 (64 * A)).natDegree ≤ DP)
    (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hBudget : 1 + |c0.re| + |c0.im| ≤ (A : ℝ)) (hClose : ‖c0 - c‖ ≤ 1 / 100)
    (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ cbPobj) (hPTop : cbP + 2 * (Dp + 1) ≤ cbPobj)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ cbPobj) (hNodeTop : nodes + 2 * m ≤ cbPobj)
    (hpc : s.pc = before.length) (hN : s.indices 27 = n) (hA : s.indices 17 = A)
    (hBase : s.indices 15 = cbPobj) (hCount : s.indices 16 = DP + 1)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s) (hMultiplier : s.registers 27 = r)
    (hObjective : ∀ k ≤ DP, s.memory (cbPobj + 2 * k) =
        ((g * NLAExponentialWeightApproximation.weightPolynomial c0 (64 * A)).coeff k).re ∧
      s.memory (cbPobj + 2 * k + 1) =
        ((g * NLAExponentialWeightApproximation.weightPolynomial c0 (64 * A)).coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ t u, execute (embedProgram before weightedProgram after stop) t s = some u ∧
      (embedProgram before weightedProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 314 ∧ t ≤ 11 + combinedWork n m DP Dp Dq ∧
      WeightedOutcome n A m DP Dp Dq cbPobj cbP cbQ nodes g p q ξ c r s u := by
  have hData0 : DataIndices m nodes cbP Dp cbQ Dq {s with pc := 0} :=
    hData.transfer (by intros; rfl)
  obtain ⟨t, u, he, hh, hp, ht, hOut⟩ :=
    weightedProgram_true_objective n A m DP Dp Dq cbPobj cbP cbQ nodes g p q ξ c c0 r
      {s with pc := 0} hn hm hDegree hPobjDegree hPdegree hQdegree hBudget hClose hNonzero
      hClear hPTop hQTop hNodeTop rfl hN hA hBase hCount hData0 hMultiplier
      hObjective hPCoeffs hQCoeffs hNodeWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hRun := embedProgram_execute before weightedProgram after stop t {s with pc := 0} u he
  rw [hStart] at hRun
  refine ⟨t, relocateState before.length u, hRun,
    embedProgram_halt_target before weightedProgram after stop u hh,
    congrArg (before.length + ·) hp, ht, ?_⟩
  exact ⟨hOut.trial, hOut.budget, hOut.degreeBudget, hOut.scale, hOut.denominator,
    hOut.phaseNorm, hOut.selected, hOut.outputNorm, hOut.retention, hOut.nodesSafe,
    hOut.memory, hOut.metadata, hOut.highRegisters, hOut.c0re, hOut.c0im, hOut.multiplier⟩

end NLAWeightedPhaseNodeMachine

end

/-! Actual fixed421-entry weighted phase and node program from ordinary input coefficient arrays with all preparation computed. -/

noncomputable section

namespace NLAComputedWeightedPhase

set_option maxRecDepth 8192

open DeterministicSpectralRegularisation NLARadiusPhaseNodeMachine
open NLAWeightedPhaseNodeMachine NLAWeightedPolynomialPreprocess
open NLAExponentialWeightApproximation NLAExponentialWeightCoefficientProgram
open NLADyadicWeightBudget NLAPolynomialCoefficientProduct
open Set Metric

def constructorStop : Instruction := .indexLiteral 1 0 106

def constructorPrefix : Program := weightedProductProgram.map (relocateInstruction 0 constructorStop)

def computedProgram : Program := embedProgram constructorPrefix weightedProgram [] .halt

theorem constructorPrefix_length : constructorPrefix.length = 106 := by decide
theorem computedProgram_length : computedProgram.length = 421 := by decide

theorem program_as_constructor : computedProgram =
    embedProgram [] weightedProductProgram (weightedProgram.map (relocateInstruction 106 .halt))
      constructorStop := by decide

theorem constructor_bridge (s : MachineState) (hpc : s.pc = 105) :
    execute computedProgram 1 s = some {s with pc := 106, indices := Function.update s.indices 1 0} := by
  have hFetch : computedProgram[105]? = some (.indexLiteral 1 0 106) := by decide
  simp [execute, step, hpc, hFetch]

def objectiveDegree (K A : ℕ) : ℕ := objectiveCount K A - 1

def computedWork (n m K A Dp Dq : ℕ) : ℕ :=
  1200 * (K * (64 * A + 1) + 1) + 12 +
    combinedWork n m (objectiveDegree K A) Dp Dq

def allocationEnd (n m K A gb : ℕ) : ℕ :=
  NLAOrdinaryPhaseMachine.pointBase (objectiveDegree K A) (objectiveBase gb K A) +
    4 * (NLAOrdinaryPhaseMachine.sampleCount (objectiveDegree K A) + m)

theorem objectiveDegree_count (K A : ℕ) (hK : 0 < K) :
    objectiveDegree K A + 1 = objectiveCount K A := by
  unfold objectiveDegree objectiveCount
  omega

/-- A deliberately generous quadratic bound for the actual naive programs.
This is separate from the manuscript's fast multipoint asymptotic claim. -/
theorem computedWork_quadratic (n m K A Dp Dq : ℕ) (hKpos : 0 < K)
    (hK : K ≤ 2 * n + 1) (hm : m ≤ n) (hDp : Dp ≤ n) (hDq : Dq ≤ n) :
    computedWork n m K A Dp Dq ≤ 120000000 * (n + A + 1) ^ 2 := by
  let L := n + A + 1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hDP : objectiveDegree K A + 1 ≤ 64 * L := by
    rw [objectiveDegree_count K A hKpos]
    unfold objectiveCount
    dsimp [L]
    omega
  have hDPsquare : (objectiveDegree K A + 1) ^ 2 ≤ (64 * L) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hDP hDP
  have hConstructor : K * (64 * A + 1) ≤ (3 * L) * (65 * L) :=
    Nat.mul_le_mul (by dsimp [L]; omega) (by dsimp [L]; omega)
  have hPreparation : m * (14 * (Dp + 1) + 14 * (Dq + 1) + 60) ≤ L * (88 * L) :=
    Nat.mul_le_mul (by dsimp [L]; omega) (by dsimp [L]; omega)
  have hSelector : (2 * n + 1) * (22 * m + 7) ≤ (3 * L) * (29 * L) :=
    Nat.mul_le_mul (by dsimp [L]; omega) (by dsimp [L]; omega)
  change computedWork n m K A Dp Dq ≤ 120000000 * L ^ 2
  unfold computedWork combinedWork
  nlinarith only [hDPsquare, hConstructor, hPreparation, hSelector, hL]

/-- No A, Taylor table, product coefficients, sampled values, node evaluations,
chosen phase, denominator or trial witness is an input. The fixed program
computes them all from g,p,q coefficient words, nodes and c0,r. -/
theorem computedProgram_correct (n m K Dp Dq gb cbP cbQ nodes : ℕ)
    (g p q : Polynomial ℂ) (ξ : ℕ → ℂ) (c c0 : ℂ) (r : ℝ) (s : MachineState)
    (hn : 2 ≤ n) (hm : m ≤ n) (hK : K ≤ 2 * n + 1)
    (hGdegree : g.natDegree < K) (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hClose : ‖c0 - c‖ ≤ 1 / 100) (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ gb) (hPTop : cbP + 2 * (Dp + 1) ≤ gb)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ gb) (hNodeTop : nodes + 2 * m ≤ gb)
    (hpc : s.pc = 0) (hN : s.indices 27 = n)
    (hGBase : s.indices 18 = gb) (hGCount : s.indices 19 = K)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s)
    (hC0 : coefficientInput s = c0) (hMultiplier : s.registers 27 = r)
    (hGCoeffs : ∀ k < K, s.memory (gb + 2 * k) = (g.coeff k).re ∧
      s.memory (gb + 2 * k + 1) = (g.coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ A k t u, A = 2 ^ k ∧
      execute computedProgram t s = some u ∧ Halted computedProgram u ∧ u.pc = 420 ∧
      t ≤ computedWork n m K A Dp Dq ∧ u.indices 17 = A ∧
      1 ≤ A ∧ coordinateBudget c0 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * coordinateBudget c0 ∧
      u.indices 28 = 2 * n + 64 * A ∧ u.indices 3 ≤ 2 * n ∧
      u.registers 26 = NLAWeightedPhaseTrials.weightedDenominator n (2 * n + 64 * A) ∧
      ‖phaseValue u‖ = 1 ∧
      outputValue u = NLAWeightedPhaseTrials.weightedTrial n (2 * n + 64 * A) (phaseValue u) (u.indices 3) ∧
      (1 ≤ ‖outputValue u‖ ∧ ‖outputValue u‖ ≤ 1 + 1 / (500 * ((2 * n + 64 * A : ℕ) : ℝ))) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
        (9 / 10 : ℝ) * ‖g.eval w * Complex.exp ((-c) * w)‖ ≤
          ‖g.eval (outputValue u) * Complex.exp ((-c) * outputValue u)‖) ∧
      (∀ i < m, ‖p.eval (ξ i)‖ / (65536 * (n : ℝ) * ((2 * n + 64 * A : ℕ) : ℝ)) ≤
        ‖(p - Polynomial.C ((r : ℂ) * outputValue u) * q).eval (ξ i)‖) ∧
      (∀ addr, 4 * m ≤ addr → (addr < gb + 2 * K ∨ allocationEnd n m K A gb ≤ addr) →
        u.memory addr = s.memory addr) ∧
      (∀ i, 23 ≤ i → i ≠ 28 → u.indices i = s.indices i) ∧
      (∀ i, 30 ≤ i → u.registers i = s.registers i) ∧
      u.registers 20 = s.registers 20 ∧ u.registers 21 = s.registers 21 ∧
      u.registers 27 = s.registers 27 := by
  have hKpos : 0 < K := by omega
  have hWords : ∀ i < K, readComplexWord s.memory gb i = g.coeff i := by
    intro i hi
    apply Complex.ext
    · exact (hGCoeffs i hi).1
    · exact (hGCoeffs i hi).2
  obtain ⟨A, k, ta, a, hApow, hCtor, _hStop, hApc, hAword, hObjBase, hObjCount,
      hApos, hBudget, hBudgetUpper, hCtorCost, hObjWords, hCtorMem, hCtorI, hCtorR⟩ :=
    weightedProductProgram_in_caller [] (weightedProgram.map (relocateInstruction 106 .halt))
      constructorStop K gb g c0 s hGdegree (by simpa using hpc) hGBase hGCount hC0 hWords
  rw [← program_as_constructor] at hCtor
  have hApc' : a.pc = 105 := by simpa using hApc
  let v : MachineState := {a with pc := 106, indices := Function.update a.indices 1 0}
  have hBridge := constructor_bridge a hApc'
  have hVData : DataIndices m nodes cbP Dp cbQ Dq v := by
    have hAData := hData.transfer (fun i hi => hCtorI i (by omega) (by omega))
    exact hAData.transfer (by intro i hi; simp [v, Function.update_of_ne (by omega : i ≠ 1)])
  have hDegreeProduct := objective_degree_lt_count K A g c0 hGdegree
  have hDPDegree : (g * weightPolynomial c0 (64 * A)).natDegree ≤ objectiveDegree K A := by
    unfold objectiveDegree
    omega
  have hDP : objectiveDegree K A ≤ 2 * n + 64 * A := by
    unfold objectiveDegree objectiveCount
    omega
  have hMemoryBelow : ∀ addr, addr < gb → v.memory addr = s.memory addr := by
    intro addr ha
    exact hCtorMem addr (Or.inl (by unfold taylorBase; omega))
  have hPWords : ∀ i ≤ Dp, v.memory (cbP + 2 * i) = (p.coeff i).re ∧
      v.memory (cbP + 2 * i + 1) = (p.coeff i).im := by
    intro i hi
    exact ⟨(hMemoryBelow _ (by omega)).trans (hPCoeffs i hi).1,
      (hMemoryBelow _ (by omega)).trans (hPCoeffs i hi).2⟩
  have hQWords : ∀ i ≤ Dq, v.memory (cbQ + 2 * i) = (q.coeff i).re ∧
      v.memory (cbQ + 2 * i + 1) = (q.coeff i).im := by
    intro i hi
    exact ⟨(hMemoryBelow _ (by omega)).trans (hQCoeffs i hi).1,
      (hMemoryBelow _ (by omega)).trans (hQCoeffs i hi).2⟩
  have hNodes : ∀ i < m, v.memory (nodes + 2 * i) = (ξ i).re ∧
      v.memory (nodes + 2 * i + 1) = (ξ i).im := by
    intro i hi
    exact ⟨(hMemoryBelow _ (by omega)).trans (hNodeWords i hi).1,
      (hMemoryBelow _ (by omega)).trans (hNodeWords i hi).2⟩
  have hObjective : ∀ i ≤ objectiveDegree K A,
      v.memory (objectiveBase gb K A + 2 * i) = ((g * weightPolynomial c0 (64 * A)).coeff i).re ∧
      v.memory (objectiveBase gb K A + 2 * i + 1) = ((g * weightPolynomial c0 (64 * A)).coeff i).im := by
    intro i hi
    have heq := hObjWords i (by rw [← objectiveDegree_count K A hKpos]; omega)
    exact ⟨congrArg Complex.re heq, congrArg Complex.im heq⟩
  have hGbLe : gb ≤ objectiveBase gb K A := by unfold objectiveBase taylorBase; omega
  obtain ⟨tb, u, hPhase, hHalt, hpcU, hPhaseCost, hOut⟩ :=
    weightedProgram_true_objective_in_caller constructorPrefix [] .halt
      n A m (objectiveDegree K A) Dp Dq (objectiveBase gb K A) cbP cbQ nodes g p q ξ c c0 r v
      hn hm hDP hDPDegree hPdegree hQdegree hBudget hClose hNonzero
      (hClear.trans hGbLe) (hPTop.trans hGbLe) (hQTop.trans hGbLe) (hNodeTop.trans hGbLe)
      (by simp [v, constructorPrefix_length])
      (by simpa [v] using (hCtorI 27 (by decide) (by decide)).trans hN)
      (by simpa [v] using hAword) (by simpa [v] using hObjBase)
      (by simpa [v, objectiveDegree_count K A hKpos] using hObjCount) hVData
      ((hCtorR 27 (by decide)).trans hMultiplier) hObjective hPWords hQWords hNodes
  change execute computedProgram tb v = some u at hPhase
  have hFirst := NLAScalarTrialSelector.execute_trans _ ta 1 s a v hCtor hBridge
  have hAll := NLAScalarTrialSelector.execute_trans _ (ta + 1) tb s v u hFirst hPhase
  have hHalted : Halted computedProgram u := by
    change computedProgram[u.pc]? = some .halt
    exact hHalt
  refine ⟨A, k, ta + 1 + tb, u, hApow, hAll, hHalted, ?_, ?_, hOut.budget,
    hApos, hBudget, hBudgetUpper, hOut.degreeBudget, hOut.trial, hOut.denominator,
    hOut.phaseNorm, hOut.selected, hOut.outputNorm, hOut.retention, hOut.nodesSafe,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [constructorPrefix_length] using hpcU
  · unfold computedWork
    omega
  · intro addr hLow hOutside
    have hCount := objectiveDegree_count K A hKpos
    have hPoint : NLAOrdinaryPhaseMachine.pointBase (objectiveDegree K A) (objectiveBase gb K A) =
        objectiveBase gb K A + 2 * objectiveCount K A := by
      unfold NLAOrdinaryPhaseMachine.pointBase
      rw [hCount]
    have hOuter : addr < NLAOrdinaryPhaseMachine.pointBase (objectiveDegree K A) (objectiveBase gb K A) ∨
        allocationEnd n m K A gb ≤ addr := by
      rcases hOutside with ha | ha
      · exact Or.inl (by rw [hPoint]; unfold objectiveBase taylorBase; omega)
      · exact Or.inr ha
    have hUMem := hOut.memory addr hLow hOuter
    have hVMem : v.memory addr = s.memory addr := by
      apply hCtorMem addr
      rcases hOutside with ha | ha
      · exact Or.inl ha
      · exact Or.inr (by unfold allocationEnd at ha; rw [hPoint] at ha; omega)
    exact hUMem.trans hVMem
  · intro i hi hi28
    have hv : v.indices i = a.indices i := by simp [v, Function.update_of_ne (by omega : i ≠ 1)]
    exact (hOut.metadata i hi hi28).trans (hv.trans (hCtorI i (by omega) (by omega)))
  · intro i hi
    exact (hOut.highRegisters i hi).trans (hCtorR i (by omega))
  · exact hOut.c0re.trans (hCtorR 20 (by decide))
  · exact hOut.c0im.trans (hCtorR 21 (by decide))
  · exact hOut.multiplier.trans (hCtorR 27 (by decide))

theorem computedProgram_in_caller (before after : Program) (stop : Instruction)
    (n m K Dp Dq gb cbP cbQ nodes : ℕ)
    (g p q : Polynomial ℂ) (ξ : ℕ → ℂ) (c c0 : ℂ) (r : ℝ) (s : MachineState)
    (hn : 2 ≤ n) (hm : m ≤ n) (hK : K ≤ 2 * n + 1)
    (hGdegree : g.natDegree < K) (hPdegree : p.natDegree ≤ Dp) (hQdegree : q.natDegree ≤ Dq)
    (hClose : ‖c0 - c‖ ≤ 1 / 100) (hNonzero : ∀ i < m, p.eval (ξ i) ≠ 0)
    (hClear : 4 * m ≤ gb) (hPTop : cbP + 2 * (Dp + 1) ≤ gb)
    (hQTop : cbQ + 2 * (Dq + 1) ≤ gb) (hNodeTop : nodes + 2 * m ≤ gb)
    (hpc : s.pc = before.length) (hN : s.indices 27 = n)
    (hGBase : s.indices 18 = gb) (hGCount : s.indices 19 = K)
    (hData : DataIndices m nodes cbP Dp cbQ Dq s)
    (hC0 : coefficientInput s = c0) (hMultiplier : s.registers 27 = r)
    (hGCoeffs : ∀ k < K, s.memory (gb + 2 * k) = (g.coeff k).re ∧
      s.memory (gb + 2 * k + 1) = (g.coeff k).im)
    (hPCoeffs : ∀ k ≤ Dp, s.memory (cbP + 2 * k) = (p.coeff k).re ∧
      s.memory (cbP + 2 * k + 1) = (p.coeff k).im)
    (hQCoeffs : ∀ k ≤ Dq, s.memory (cbQ + 2 * k) = (q.coeff k).re ∧
      s.memory (cbQ + 2 * k + 1) = (q.coeff k).im)
    (hNodeWords : ∀ i < m, s.memory (nodes + 2 * i) = (ξ i).re ∧
      s.memory (nodes + 2 * i + 1) = (ξ i).im) :
    ∃ A k t u, A = 2 ^ k ∧
      execute (embedProgram before computedProgram after stop) t s = some u ∧
      (embedProgram before computedProgram after stop)[u.pc]? = some stop ∧ u.pc = before.length + 420 ∧
      t ≤ computedWork n m K A Dp Dq ∧ u.indices 17 = A ∧
      1 ≤ A ∧ coordinateBudget c0 ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * coordinateBudget c0 ∧
      u.indices 28 = 2 * n + 64 * A ∧ u.indices 3 ≤ 2 * n ∧
      u.registers 26 = NLAWeightedPhaseTrials.weightedDenominator n (2 * n + 64 * A) ∧
      ‖phaseValue u‖ = 1 ∧
      outputValue u = NLAWeightedPhaseTrials.weightedTrial n (2 * n + 64 * A) (phaseValue u) (u.indices 3) ∧
      (1 ≤ ‖outputValue u‖ ∧ ‖outputValue u‖ ≤ 1 + 1 / (500 * ((2 * n + 64 * A : ℕ) : ℝ))) ∧
      (∀ w : ℂ, ‖w‖ = 1 →
        (9 / 10 : ℝ) * ‖g.eval w * Complex.exp ((-c) * w)‖ ≤
          ‖g.eval (outputValue u) * Complex.exp ((-c) * outputValue u)‖) ∧
      (∀ i < m, ‖p.eval (ξ i)‖ / (65536 * (n : ℝ) * ((2 * n + 64 * A : ℕ) : ℝ)) ≤
        ‖(p - Polynomial.C ((r : ℂ) * outputValue u) * q).eval (ξ i)‖) ∧
      (∀ addr, 4 * m ≤ addr → (addr < gb + 2 * K ∨ allocationEnd n m K A gb ≤ addr) →
        u.memory addr = s.memory addr) ∧
      (∀ i, 23 ≤ i → i ≠ 28 → u.indices i = s.indices i) ∧
      (∀ i, 30 ≤ i → u.registers i = s.registers i) ∧
      u.registers 20 = s.registers 20 ∧ u.registers 21 = s.registers 21 ∧
      u.registers 27 = s.registers 27 := by
  have hData0 : DataIndices m nodes cbP Dp cbQ Dq {s with pc := 0} :=
    hData.transfer (by intros; rfl)
  obtain ⟨A, k, t, u, hApow, hRun, hHalt, hPc, ht, hAword, hApos, hBudget, hBudgetUpper,
      hJ, hTrial, hDen, hNorm, hSelected, hOutNorm, hRetention, hGood, hMem, hI, hR, hCRe, hCIm, hMult⟩ :=
    computedProgram_correct n m K Dp Dq gb cbP cbQ nodes g p q ξ c c0 r {s with pc := 0}
      hn hm hK hGdegree hPdegree hQdegree hClose hNonzero hClear hPTop hQTop hNodeTop
      rfl hN hGBase hGCount hData0 hC0 hMultiplier hGCoeffs hPCoeffs hQCoeffs hNodeWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before computedProgram after stop t {s with pc := 0} u hRun
  rw [hStart] at hAll
  exact ⟨A, k, t, relocateState before.length u, hApow, hAll,
    embedProgram_halt_target before computedProgram after stop u hHalt,
    congrArg (before.length + ·) hPc, ht, hAword, hApos, hBudget, hBudgetUpper,
    hJ, hTrial, hDen, hNorm, hSelected, hOutNorm, hRetention, hGood, hMem, hI, hR, hCRe, hCIm, hMult⟩

end NLAComputedWeightedPhase

end

/-! Actual positive Gram and Schur matrices construct every pivot and a computed balanced recursive two-sided inverse. -/

noncomputable section

namespace NLAPositiveGramSchur

open Matrix DeterministicSpectralRegularisation NLAStructuredCorrection
open scoped ComplexConjugate Matrix.Norms.L2Operator ComplexOrder

/-- An actual invertible candidate has a positive definite Gram matrix. -/
theorem gram_posDef {n : ℕ} (A : CMatrix n) (hA : IsUnit A) : (Aᴴ * A).PosDef := by
  exact Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_iff_isUnit.mpr hA)

/-- Positive Gram data constructs its inverse; no inverse matrix is supplied. -/
theorem positive_inverse {n : ℕ} (G : CMatrix n) (hG : G.PosDef) :
    G⁻¹ * G = 1 ∧ G * G⁻¹ = 1 := by
  letI := hG.isUnit.invertible
  exact ⟨Matrix.inv_mul_of_invertible G, Matrix.mul_inv_of_invertible G⟩

theorem gram_inverse {n : ℕ} (A : CMatrix n) (hA : IsUnit A) :
    (Aᴴ * A)⁻¹ * (Aᴴ * A) = 1 ∧ (Aᴴ * A) * (Aᴴ * A)⁻¹ = 1 :=
  positive_inverse (Aᴴ * A) (gram_posDef A hA)

/-- Every principal submatrix selected by an injective map is positive and
has an actual two-sided inverse, including empty principal blocks. -/
theorem principal_inverse {n m : ℕ} (G : CMatrix n) (hG : G.PosDef)
    (e : Fin m → Fin n) (he : Function.Injective e) :
    (G.submatrix e e).PosDef ∧ (G.submatrix e e)⁻¹ * G.submatrix e e = 1 ∧
      G.submatrix e e * (G.submatrix e e)⁻¹ = 1 :=
  ⟨hG.submatrix he, positive_inverse (G.submatrix e e) (hG.submatrix he)⟩

theorem left_principal_posDef {m n : ℕ} (M : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D : CMatrix n)
    (hG : (Matrix.fromBlocks M B C D).PosDef) : M.PosDef := by
  have h := hG.submatrix (e := Sum.inl) Sum.inl_injective
  have hEq : (Matrix.fromBlocks M B C D).submatrix Sum.inl Sum.inl = M := by ext i j; rfl
  rw [hEq] at h
  exact h

/-- The Schur embedding retains its lower input coordinates, hence is injective. -/
theorem schur_embedding_injective {m n : ℕ} (K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) :
    Function.Injective (Matrix.fromRows (-(K * B)) (1 : CMatrix n)).mulVec := by
  intro x y h
  funext i
  have hi := congrFun h (Sum.inr i)
  simpa [Matrix.fromRows_mulVec] using hi

/-- Congruence with the actual elimination embedding equals the exact Schur
complement; no symmetry or off-diagonal information is dropped. -/
theorem schur_congruence {m n : ℕ} (M K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D : CMatrix n)
    (hMK : M * K = 1) :
    (Matrix.fromRows (-(K * B)) (1 : CMatrix n))ᴴ * Matrix.fromBlocks M B C D *
      Matrix.fromRows (-(K * B)) (1 : CMatrix n) = D - C * K * B := by
  have h := NLAStructuredCorrection.schur_right_elimination M K B C D hMK
  rw [Matrix.mul_assoc, h]
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]
  simp

/-- Positive definiteness constructs the leading pivot, and its exact Schur
complement is again positive definite. No pivot-inverse premise occurs. -/
theorem schur_posDef {m n : ℕ} (M : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D : CMatrix n)
    (hG : (Matrix.fromBlocks M B C D).PosDef) :
    M.PosDef ∧ (D - C * M⁻¹ * B).PosDef := by
  have hM := left_principal_posDef M B C D hG
  have h := hG.conjTranspose_mul_mul_same (schur_embedding_injective M⁻¹ B)
  rw [schur_congruence M M⁻¹ B C D (positive_inverse M hM).2] at h
  exact ⟨hM, h⟩

/-- The standard recursive inverse formula now has no supplied principal or
Schur inverse. Both are the actual inverses of positive definite matrices. -/
theorem schur_inverse_no_witness {m n : ℕ} (M : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D : CMatrix n)
    (hG : (Matrix.fromBlocks M B C D).PosDef) :
    schurBlockInverse M⁻¹ B C (D - C * M⁻¹ * B)⁻¹ * Matrix.fromBlocks M B C D = 1 ∧
      Matrix.fromBlocks M B C D * schurBlockInverse M⁻¹ B C (D - C * M⁻¹ * B)⁻¹ = 1 := by
  have h := schur_posDef M B C D hG
  exact schurBlockInverse_correct M M⁻¹ B C D (D - C * M⁻¹ * B)⁻¹
    (positive_inverse M h.1).1 (positive_inverse _ h.2).1

/-- The source four-factor inverse uses the inverse of its actual Gram matrix;
no Gram inverse certificate or auxiliary inverse is passed in. -/
theorem auxiliary_inverse_no_gram_witness {n : ℕ} (H₁ Y H₂ : CMatrix n)
    (hH₁ : IsUnit H₁) (hY : IsUnit Y) (hH₂ : IsUnit H₂) :
    let A := H₁ * Y * H₂
    (H₂ * (Aᴴ * A)⁻¹ * Aᴴ * H₁) * Y = 1 ∧
      Y * (H₂ * (Aᴴ * A)⁻¹ * Aᴴ * H₁) = 1 := by
  dsimp only
  exact inverse_from_auxiliary_gram_no_witness H₁ Y H₂ (H₁ * Y * H₂)
    ((H₁ * Y * H₂)ᴴ * (H₁ * Y * H₂))⁻¹ rfl
    (gram_inverse (H₁ * Y * H₂) ((hH₁.mul hY).mul hH₂)).1

/-- The existing source half-unit basis budget establishes invertibility of
its candidate, rather than assuming an inverse for that candidate. -/
theorem candidate_isUnit_of_near_basis {n : ℕ} (Xtrue V X : CMatrix n)
    (hRight : Xtrue * V = 1) (hLeft : V * Xtrue = 1)
    (hSmall : ‖V‖ * ‖X - Xtrue‖ ≤ 1 / 2) : IsUnit X := by
  obtain ⟨W, hXW, hWX, hBound⟩ := near_basis_has_inverse_with_two_bound Xtrue V X hRight hLeft hSmall
  exact ⟨⟨X, W, hXW, hWX⟩, rfl⟩

theorem candidate_gram_posDef_of_near_basis {n : ℕ} (Xtrue V X : CMatrix n)
    (hRight : Xtrue * V = 1) (hLeft : V * Xtrue = 1)
    (hSmall : ‖V‖ * ‖X - Xtrue‖ ≤ 1 / 2) : (Xᴴ * X).PosDef :=
  gram_posDef X (candidate_isUnit_of_near_basis Xtrue V X hRight hLeft hSmall)

/-- A computed left inverse of a positive matrix equals its canonical inverse. -/
theorem left_inverse_unique {n : ℕ} (M K : CMatrix n) (hM : M.PosDef) (hKM : K * M = 1) :
    K = M⁻¹ := by
  calc
    K = K * (M * M⁻¹) := by rw [(positive_inverse M hM).2, mul_one]
    _ = (K * M) * M⁻¹ := by rw [Matrix.mul_assoc]
    _ = M⁻¹ := by rw [hKM, one_mul]

def splitMatrix (m n : ℕ) (A : CMatrix (m + n)) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ := A.submatrix finSumFinEquiv finSumFinEquiv

def mergeMatrix (m n : ℕ) (G : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) : CMatrix (m + n) :=
  G.submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem merge_split (m n : ℕ) (A : CMatrix (m + n)) :
    mergeMatrix m n (splitMatrix m n A) = A := by
  ext i j
  simp [mergeMatrix, splitMatrix, Matrix.submatrix]

theorem merge_mul (m n : ℕ) (G H : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    mergeMatrix m n G * mergeMatrix m n H = mergeMatrix m n (G * H) :=
  Matrix.submatrix_mul_equiv G H finSumFinEquiv.symm finSumFinEquiv.symm finSumFinEquiv.symm

theorem merge_one (m n : ℕ) : mergeMatrix m n (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) = 1 := by
  ext i j
  simp [mergeMatrix, Matrix.submatrix, Matrix.one_apply]

theorem split_posDef (m n : ℕ) (A : CMatrix (m + n)) (hA : A.PosDef) :
    (splitMatrix m n A).PosDef := hA.submatrix finSumFinEquiv.injective

/-- A finite recursion plan specifies only dimensions, never a pivot or inverse. -/
inductive PivotTree where
  | leaf (order : ℕ)
  | node (left right : PivotTree)

def PivotTree.size : PivotTree → ℕ
  | .leaf n => n
  | .node l r => l.size + r.size

/-- The exact block recursion, with actual inverses only at its leaves. -/
def treeInverse : (tree : PivotTree) → CMatrix tree.size → CMatrix tree.size
  | .leaf _, A => A⁻¹
  | .node l r, A =>
    let G := splitMatrix l.size r.size A
    let K := treeInverse l G.toBlocks₁₁
    let S := G.toBlocks₂₂ - G.toBlocks₂₁ * K * G.toBlocks₁₂
    mergeMatrix l.size r.size (schurBlockInverse K G.toBlocks₁₂ G.toBlocks₂₁ (treeInverse r S))

/-- Every internal leading pivot and Schur complement, and every leaf, is
positive. This is a proved property of the actual recursive matrices. -/
def PivotsPositive : (tree : PivotTree) → CMatrix tree.size → Prop
  | .leaf _, A => A.PosDef
  | .node l r, A =>
    let G := splitMatrix l.size r.size A
    let M := G.toBlocks₁₁
    let K := treeInverse l M
    let S := G.toBlocks₂₂ - G.toBlocks₂₁ * K * G.toBlocks₁₂
    M.PosDef ∧ PivotsPositive l M ∧ S.PosDef ∧ PivotsPositive r S

/-- Every recursive pivot exists and the recursively assembled matrix is an
actual two-sided inverse. No recursive pivot/inverse certificate is supplied. -/
theorem treeInverse_certified (tree : PivotTree) (A : CMatrix tree.size) (hA : A.PosDef) :
    PivotsPositive tree A ∧ treeInverse tree A * A = 1 ∧ A * treeInverse tree A = 1 := by
  induction tree with
  | leaf n => exact ⟨hA, positive_inverse A hA⟩
  | node l r ihL ihR =>
    change CMatrix (l.size + r.size) at A
    let G := splitMatrix l.size r.size A
    let M := G.toBlocks₁₁
    let B := G.toBlocks₁₂
    let C := G.toBlocks₂₁
    let D := G.toBlocks₂₂
    let K := treeInverse l M
    let S := D - C * K * B
    let Q := schurBlockInverse K B C (treeInverse r S)
    have hBlock : Matrix.fromBlocks M B C D = G := Matrix.fromBlocks_toBlocks G
    have hG : G.PosDef := split_posDef l.size r.size A hA
    have hBlockPos : (Matrix.fromBlocks M B C D).PosDef := hBlock.symm ▸ hG
    have hM := left_principal_posDef M B C D hBlockPos
    obtain ⟨hPivL, hKM, hMK⟩ := ihL M hM
    have hK : K = M⁻¹ := left_inverse_unique M K hM hKM
    have hS : S.PosDef := by
      dsimp only [S]
      rw [hK]
      exact (schur_posDef M B C D hBlockPos).2
    obtain ⟨hPivR, hTS, hST⟩ := ihR S hS
    have hInv := schurBlockInverse_correct M K B C D (treeInverse r S) hKM hTS
    rw [hBlock] at hInv
    have hBack : mergeMatrix l.size r.size G = A := merge_split l.size r.size A
    refine ⟨?_, ?_, ?_⟩
    · change M.PosDef ∧ PivotsPositive l M ∧ S.PosDef ∧ PivotsPositive r S
      exact ⟨hM, hPivL, hS, hPivR⟩
    · change mergeMatrix l.size r.size Q * A = 1
      calc
        _ = mergeMatrix l.size r.size Q * mergeMatrix l.size r.size G := by rw [hBack]
        _ = mergeMatrix l.size r.size (Q * G) := merge_mul _ _ _ _
        _ = 1 := by rw [hInv.1, merge_one]
    · change A * mergeMatrix l.size r.size Q = 1
      calc
        _ = mergeMatrix l.size r.size G * mergeMatrix l.size r.size Q := by rw [hBack]
        _ = mergeMatrix l.size r.size (G * Q) := merge_mul _ _ _ _
        _ = 1 := by rw [hInv.2, merge_one]

/-- Deterministic half-size subdivision. The effective leaf threshold is at
least one, so the constructor terminates even for a supplied zero width. -/
def balancedTree (w n : ℕ) : PivotTree :=
  if hn : n ≤ max 1 w then .leaf n
  else .node (balancedTree w (n / 2)) (balancedTree w (n - n / 2))
termination_by n
decreasing_by all_goals omega

theorem balancedTree_size (w n : ℕ) : (balancedTree w n).size = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [balancedTree]
    split_ifs with hn
    · rfl
    · simp only [PivotTree.size]
      rw [ih (n / 2) (by omega), ih (n - n / 2) (by omega)]
      omega

/-- Reindex an actual tree inverse back to any equivalent finite index set. -/
theorem treeInverse_transport (tree : PivotTree) (n : ℕ) (e : Fin tree.size ≃ Fin n)
    (A : CMatrix n) (hA : A.PosDef) :
    PivotsPositive tree (A.submatrix e e) ∧
      (treeInverse tree (A.submatrix e e)).submatrix e.symm e.symm * A = 1 ∧
      A * (treeInverse tree (A.submatrix e e)).submatrix e.symm e.symm = 1 := by
  let B := A.submatrix e e
  let K := treeInverse tree B
  have h := treeInverse_certified tree B (hA.submatrix e.injective)
  have hBack : B.submatrix e.symm e.symm = A := by
    ext i j
    simp [B, Matrix.submatrix]
  refine ⟨h.1, ?_, ?_⟩
  · change K.submatrix e.symm e.symm * A = 1
    calc
      _ = K.submatrix e.symm e.symm * B.submatrix e.symm e.symm := by rw [hBack]
      _ = (K * B).submatrix e.symm e.symm := Matrix.submatrix_mul_equiv K B e.symm e.symm e.symm
      _ = 1 := by rw [h.2.1]; ext i j; simp [Matrix.submatrix, Matrix.one_apply]
  · change A * K.submatrix e.symm e.symm = 1
    calc
      _ = B.submatrix e.symm e.symm * K.submatrix e.symm e.symm := by rw [hBack]
      _ = (B * K).submatrix e.symm e.symm := Matrix.submatrix_mul_equiv B K e.symm e.symm e.symm
      _ = 1 := by rw [h.2.2]; ext i j; simp [Matrix.submatrix, Matrix.one_apply]

/-- The source's balanced exact inverse construction. Its recursion plan is
computed from dimensions and width; no plan or pivot certificate is an input. -/
def balancedInverse (w n : ℕ) (A : CMatrix n) : CMatrix n :=
  let e := finCongr (balancedTree_size w n)
  (treeInverse (balancedTree w n) (A.submatrix e e)).submatrix e.symm e.symm

theorem balancedInverse_certified (w n : ℕ) (A : CMatrix n) (hA : A.PosDef) :
    PivotsPositive (balancedTree w n)
      (A.submatrix (finCongr (balancedTree_size w n)) (finCongr (balancedTree_size w n))) ∧
      balancedInverse w n A * A = 1 ∧ A * balancedInverse w n A = 1 :=
  treeInverse_transport (balancedTree w n) n (finCongr (balancedTree_size w n)) A hA

theorem balancedInverse_eq_inverse (w n : ℕ) (A : CMatrix n) (hA : A.PosDef) :
    balancedInverse w n A = A⁻¹ :=
  left_inverse_unique A (balancedInverse w n A) hA (balancedInverse_certified w n A hA).2.1

/-- The source four-factor identity with the actual recursively constructed
Gram inverse. Only invertibility of the underlying three factors is needed. -/
theorem auxiliary_inverse_balanced (w n : ℕ) (H₁ Y H₂ : CMatrix n)
    (hH₁ : IsUnit H₁) (hY : IsUnit Y) (hH₂ : IsUnit H₂) :
    let A := H₁ * Y * H₂
    let K := balancedInverse w n (Aᴴ * A)
    (H₂ * K * Aᴴ * H₁) * Y = 1 ∧ Y * (H₂ * K * Aᴴ * H₁) = 1 := by
  dsimp only
  apply inverse_from_auxiliary_gram_no_witness H₁ Y H₂ (H₁ * Y * H₂) _ rfl
  exact (balancedInverse_certified w n _ (gram_posDef _ ((hH₁.mul hY).mul hH₂))).2.1

/-- Injectivity of a square product forces injectivity, hence invertibility,
of its right factor; no coordinate inverse is supplied. -/
theorem right_factor_isUnit {n : ℕ} (X₀ Y : CMatrix n) (h : IsUnit (X₀ * Y)) : IsUnit Y := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr h
  intro x y hxy
  apply hi
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- A source basis-error budget in the original coordinates constructs the
coordinate inverse and every auxiliary Gram pivot. Candidate or Gram inverses
are not supplied. Auxiliary-node invertibility remains an explicit input. -/
theorem auxiliary_inverse_of_original_basis_budget (w n : ℕ) (Xtrue V X₀ Y H₁ H₂ : CMatrix n)
    (hRight : Xtrue * V = 1) (hLeft : V * Xtrue = 1)
    (hSmall : ‖V‖ * ‖X₀ * Y - Xtrue‖ ≤ 1 / 2)
    (hH₁ : IsUnit H₁) (hH₂ : IsUnit H₂) :
    let A := H₁ * Y * H₂
    let K := balancedInverse w n (Aᴴ * A)
    (Aᴴ * A).PosDef ∧
      PivotsPositive (balancedTree w n)
        ((Aᴴ * A).submatrix (finCongr (balancedTree_size w n)) (finCongr (balancedTree_size w n))) ∧
      (H₂ * K * Aᴴ * H₁) * Y = 1 ∧ Y * (H₂ * K * Aᴴ * H₁) = 1 := by
  have hY := right_factor_isUnit X₀ Y
    (candidate_isUnit_of_near_basis Xtrue V (X₀ * Y) hRight hLeft hSmall)
  have hGram := gram_posDef (H₁ * Y * H₂) ((hH₁.mul hY).mul hH₂)
  exact ⟨hGram, (balancedInverse_certified w n _ hGram).1,
    auxiliary_inverse_balanced w n H₁ Y H₂ hH₁ hY hH₂⟩

end NLAPositiveGramSchur

end

/-! Actual Cauchy lists discharge auxiliary inverse hypotheses for the source four-factor balanced Gram inverse. -/

noncomputable section

namespace NLACauchyGramInverse

open Matrix DeterministicSpectralRegularisation NLAStructuredCorrection NLAPositiveGramSchur
open scoped ComplexConjugate Matrix.Norms.L2Operator ComplexOrder

/-- The exact source Cauchy arrays are invertible from their distinct and
disjoint nodes. No inverse or determinant certificate is supplied. -/
theorem cauchyArray_isUnit {n : ℕ} (a b : Fin n → ℂ)
    (ha : Function.Injective a) (hb : Function.Injective b) (hApart : ∀ i j, a i ≠ b j) :
    IsUnit (cauchyArray a b) := by
  have hEq : cauchyArray a b = NLACauchyInvertibility.cauchyMatrix a b := by
    ext i j
    rfl
  rw [hEq]
  exact NLACauchyInvertibility.cauchy_isUnit a b ha hb hApart

/-- Actual distinct/disjoint Cauchy nodes and the original-coordinate basis
budget construct every Gram pivot and the source four-factor coordinate
inverse. No candidate, Cauchy, principal, Schur or Gram inverse is input. -/
theorem cauchy_gram_inverse_of_original_basis_budget (w n : ℕ)
    (a eigenvals z b : Fin n → ℂ) (Xtrue V X₀ Y : CMatrix n)
    (ha : Function.Injective a) (hEigenvals : Function.Injective eigenvals)
    (hz : Function.Injective z) (hb : Function.Injective b)
    (hLeftApart : ∀ i j, a i ≠ eigenvals j) (hRightApart : ∀ i j, z i ≠ b j)
    (hTrueRight : Xtrue * V = 1) (hTrueLeft : V * Xtrue = 1)
    (hSmall : ‖V‖ * ‖X₀ * Y - Xtrue‖ ≤ 1 / 2) :
    let H₁ := cauchyArray a eigenvals
    let H₂ := cauchyArray z b
    let A := H₁ * Y * H₂
    let K := balancedInverse w n (Aᴴ * A)
    (Aᴴ * A).PosDef ∧
      PivotsPositive (balancedTree w n)
        ((Aᴴ * A).submatrix (finCongr (balancedTree_size w n)) (finCongr (balancedTree_size w n))) ∧
      (H₂ * K * Aᴴ * H₁) * Y = 1 ∧ Y * (H₂ * K * Aᴴ * H₁) = 1 := by
  exact auxiliary_inverse_of_original_basis_budget w n Xtrue V X₀ Y
    (cauchyArray a eigenvals) (cauchyArray z b) hTrueRight hTrueLeft hSmall
    (cauchyArray_isUnit a eigenvals ha hEigenvals hLeftApart)
    (cauchyArray_isUnit z b hz hb hRightApart)

end NLACauchyGramInverse

end

/-! Actual source scaled basis, explicit dual and C-equals100 node accuracy derive inverse and Frobenius correction budgets. -/

noncomputable section

namespace NLASourceDiagonalisationAccuracy

open Matrix WithLp DeterministicSpectralRegularisation
open NLAResolventTrueVectors NLAResolventVectorAccuracy NLAMatrixVectorNormBridge
open NLAResolventVectorAlgebra NLAStructuredCorrection
open scoped BigOperators Matrix.Norms.L2Operator

theorem column_norm_square {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (j : Fin m) :
    ‖columnMatrix A j‖ ^ 2 = ∑ i, ‖A i j‖ ^ 2 := by
  rw [column_operator_norm_eq_euclidean]
  exact EuclideanSpace.norm_sq_eq _

theorem row_norm_square {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) :
    ‖rowMatrix A i‖ ^ 2 = ∑ j, ‖A i j‖ ^ 2 := by
  rw [row_operator_norm_eq_euclidean]
  exact EuclideanSpace.norm_sq_eq _

theorem frobenius_le_dimension_mul_columns {n : ℕ} (hn : 1 ≤ n) (A : CMatrix n)
    (M : ℝ) (hM : 0 ≤ M) (hColumns : ∀ j, ‖columnMatrix A j‖ ≤ M) :
    Real.sqrt (frobeniusSquared A) ≤ (n : ℝ) * M := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hSq : frobeniusSquared A ≤ (n : ℝ) * M ^ 2 := by
    unfold frobeniusSquared
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, ‖columnMatrix A j‖ ^ 2 := by simp only [column_norm_square]
      _ ≤ ∑ _j : Fin n, M ^ 2 := Finset.sum_le_sum (fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hColumns j) 2)
      _ = _ := by simp
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg M]

theorem frobenius_le_dimension_mul_rows {n : ℕ} (hn : 1 ≤ n) (A : CMatrix n)
    (M : ℝ) (hM : 0 ≤ M) (hRows : ∀ i, ‖rowMatrix A i‖ ≤ M) :
    Real.sqrt (frobeniusSquared A) ≤ (n : ℝ) * M := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hSq : frobeniusSquared A ≤ (n : ℝ) * M ^ 2 := by
    unfold frobeniusSquared
    calc
      _ = ∑ i, ‖rowMatrix A i‖ ^ 2 := by simp only [row_norm_square]
      _ ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hRows i) 2)
      _ = _ := by simp
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg M]

/-- Only actual maximal-entry choices and the source's norm-estimate output
are stored. No inverse, residual, basis-error or correction budget is a field. -/
structure Choices {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ) where
  rightRow : Fin n → Fin r
  rightCol : Fin n → Fin r
  leftRow : Fin n → Fin s
  leftCol : Fin n → Fin s
  rightMax : ∀ i k l, ‖(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k l‖ ≤
    ‖(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (rightRow i) (rightCol i)‖
  leftMax : ∀ i k l, ‖(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k l‖ ≤
    ‖(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (leftRow i) (leftCol i)‖
  estimate : Fin n → ℝ
  estimateLower : ∀ i, ‖sourceRight D (z i) (rightCol i)‖ ≤ estimate i
  estimateUpper : ∀ i, estimate i ≤ (9 / 8 : ℝ) * ‖sourceRight D (z i) (rightCol i)‖

def candidateBasis {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) : CMatrix n := fun i j =>
  sourceRight D (z j) (C.rightCol j) i 0 / (C.estimate j : ℂ)

def trueBasis {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) : CMatrix n := fun i j =>
  sourceRight D (D.μ j) (C.rightCol j) i 0 / (C.estimate j : ℂ)

def trueDual {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) : CMatrix n := fun i j =>
  (C.estimate i : ℂ) * sourceLeft D (D.μ i) (C.leftRow i) 0 j /
    sourcePairing D (D.μ i) (C.rightCol i) (C.leftRow i)

theorem source_dimension_bound {n r s : ℕ} (D : SourceData n r s) :
    (n : ℝ) ≤ D.H ∧ 2 * (n : ℝ) ≤ D.H ^ (2 * n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := D.dimension; omega : 1 ≤ n)
  have hH1 : 1 ≤ D.H := by linarith [D.H_large]
  have hnH : (n : ℝ) ≤ D.H := by
    simpa using (pow_le_pow_right₀ hn1 (by norm_num : 1 ≤ 4)).trans D.dimension_H
  refine ⟨hnH, ?_⟩
  calc
    2 * (n : ℝ) ≤ D.H * D.H := by nlinarith [D.H_large]
    _ = D.H ^ 2 := by ring
    _ ≤ _ := pow_le_pow_right₀ hH1 (by have := D.dimension; omega)

theorem root_accuracy_lipschitz {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f f' : ℂ → G) (μ z : ℂ) (H K : ℝ) (hH : 0 < H)
    (hDeriv : ∀ w, ‖w - μ‖ ≤ (2 * H)⁻¹ → HasDerivAt f (f' w) w)
    (hCap : ∀ w, ‖w - μ‖ ≤ (2 * H)⁻¹ → ‖f' w‖ ≤ K)
    (hz : ‖z - μ‖ ≤ (2 * H)⁻¹) : ‖f z - f μ‖ ≤ K * ‖z - μ‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (s := Metric.closedBall μ ((2 * H)⁻¹)) (x := μ) (y := z)
  · intro w hw
    exact (hDeriv w (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw)).hasDerivWithinAt
  · intro w hw
    exact hCap w (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw)
  · exact convex_closedBall _ _
  · exact Metric.mem_closedBall_self (by positivity)
  · simpa only [Metric.mem_closedBall, dist_eq_norm] using hz

theorem source_vector_lipschitz {n r s : ℕ} (D : SourceData n r s) (i : Fin n)
    (z : ℂ) (j : Fin r) (k : Fin s) (hz : ‖z - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    ‖sourceRight D z j - sourceRight D (D.μ i) j‖ ≤ D.H ^ (8 * n) * ‖z - D.μ i‖ := by
  have hDisk := hz.trans (NLAResolventCofactorSelection.source_root_accuracy_mem_disk
    (by have := D.dimension; omega) D.H D.H_large)
  exact root_accuracy_lipschitz (fun w => sourceRight D w j)
    (fun w => NLAResolventVectorDerivatives.rightVectorDerivative
      D.eigenvals w D.Q D.F D.S D.X₀ j) (D.μ i) z D.H (D.H ^ (8 * n))
    (by linarith [D.H_large])
    (fun w hw => NLAResolventVectorDerivatives.rightVector_hasDerivAt D.eigenvals w
      D.Q D.F D.S D.X₀ j (source_disk_away D i w hw))
    (fun w hw => (source_disk_vector_caps D i w j k hw).2.2.1) hDisk

theorem chosen_norm_comparison {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (i : Fin n) (hz : ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    0 < C.estimate i ∧
    D.H⁻¹ ^ (8 * n) / 2 ≤ C.estimate i ∧
    C.estimate i ≤ 2 * D.H ^ (6 * n) ∧
    (3 / 4 : ℝ) * ‖sourceRight D (D.μ i) (C.rightCol i)‖ ≤
      ‖sourceRight D (z i) (C.rightCol i)‖ ∧
    ‖sourceRight D (z i) (C.rightCol i)‖ ≤
      (5 / 4 : ℝ) * ‖sourceRight D (D.μ i) (C.rightCol i)‖ := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hLower := (selected_true_vector_norm_lower D i (z i) hz
    (C.rightRow i) (C.rightCol i) (C.leftRow i) (C.leftCol i) (C.rightMax i) (C.leftMax i)).1
  change D.H⁻¹ ^ (8 * n) ≤ ‖sourceRight D (D.μ i) (C.rightCol i)‖ at hLower
  have hAccuracy := source_resolvent_vector_accuracy D i (z i) hz
    (C.rightRow i) (C.rightCol i) (C.leftRow i) (C.leftCol i) (C.rightMax i) (C.leftMax i)
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast (by have := D.dimension; omega : 1 ≤ n)
  have hRel : 1 / (100 * (n : ℝ) ^ 2) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 100 * (n : ℝ) ^ 2)).mpr
    nlinarith
  have hSmall := mul_le_mul_of_nonneg_right hRel
    (norm_nonneg (sourceRight D (D.μ i) (C.rightCol i)))
  have hDiff := abs_lt.mp hAccuracy.2.2.1
  have hLo : (3 / 4 : ℝ) * ‖sourceRight D (D.μ i) (C.rightCol i)‖ ≤
      ‖sourceRight D (z i) (C.rightCol i)‖ := by linarith [hDiff.1]
  have hHi : ‖sourceRight D (z i) (C.rightCol i)‖ ≤
      (5 / 4 : ℝ) * ‖sourceRight D (D.μ i) (C.rightCol i)‖ := by linarith [hDiff.2]
  have hPos : 0 < D.H⁻¹ ^ (8 * n) := by positivity
  have hτ : 0 < C.estimate i := by linarith [C.estimateLower i]
  have hDisk := hz.trans (NLAResolventCofactorSelection.source_root_accuracy_mem_disk
    (by have := D.dimension; omega) D.H D.H_large)
  have hCap := (source_disk_vector_caps D i (z i) (C.rightCol i) (C.leftRow i) hDisk).1
  exact ⟨hτ, by linarith [C.estimateLower i], by nlinarith [C.estimateUpper i], hLo, hHi⟩

theorem candidate_column {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (i : Fin n) :
    columnMatrix (candidateBasis C) i = (C.estimate i : ℂ)⁻¹ •
      sourceRight D (z i) (C.rightCol i) := by
  ext j k
  fin_cases k
  simp [columnMatrix, candidateBasis, div_eq_mul_inv, mul_comm]

theorem true_column {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (i : Fin n) :
    columnMatrix (trueBasis C) i = (C.estimate i : ℂ)⁻¹ •
      sourceRight D (D.μ i) (C.rightCol i) := by
  ext j k
  fin_cases k
  simp [columnMatrix, trueBasis, div_eq_mul_inv, mul_comm]

theorem scaled_column_norms {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (i : Fin n) (hz : ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    (8 / 9 : ℝ) ≤ ‖columnMatrix (candidateBasis C) i‖ ∧
    ‖columnMatrix (candidateBasis C) i‖ ≤ 1 ∧
    (1 / 2 : ℝ) ≤ ‖columnMatrix (trueBasis C) i‖ ∧
    ‖columnMatrix (trueBasis C) i‖ ≤ 2 := by
  have h := chosen_norm_comparison C i hz
  have hq : ‖columnMatrix (candidateBasis C) i‖ =
      ‖sourceRight D (z i) (C.rightCol i)‖ / C.estimate i := by
    rw [candidate_column, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h.1, div_eq_mul_inv, mul_comm]
  have ht : ‖columnMatrix (trueBasis C) i‖ =
      ‖sourceRight D (D.μ i) (C.rightCol i)‖ / C.estimate i := by
    rw [true_column, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h.1, div_eq_mul_inv, mul_comm]
  rw [hq, ht]
  refine ⟨(le_div_iff₀ h.1).mpr ?_, (div_le_iff₀ h.1).mpr ?_,
    (le_div_iff₀ h.1).mpr ?_, (div_le_iff₀ h.1).mpr ?_⟩
  · linarith [C.estimateUpper i]
  · simpa using C.estimateLower i
  · nlinarith [C.estimateUpper i]
  · linarith [C.estimateLower i]

theorem cross_pairing_zero {n : ℕ} (B : CMatrix n) (μ : Fin n → ℂ)
    (hμ : Function.Injective μ) (i j : Fin n) (hij : i ≠ j)
    (L : Matrix (Fin 1) (Fin n) ℂ) (R : Matrix (Fin n) (Fin 1) ℂ)
    (hL : L * B = μ i • L) (hR : B * R = μ j • R) : (L * R) 0 0 = 0 := by
  have h := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ => A 0 0) (Matrix.mul_assoc L B R)
  rw [hL, hR, Matrix.smul_mul, Matrix.mul_smul] at h
  simp only [Matrix.smul_apply, smul_eq_mul] at h
  have hGap : μ i - μ j ≠ 0 := sub_ne_zero.mpr (fun he => hij (hμ he))
  exact (mul_eq_zero.mp (show (μ i - μ j) * (L * R) 0 0 = 0 by linear_combination h)).resolve_left hGap

theorem true_dual_inverse {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (hz : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    trueDual C * trueBasis C = 1 ∧ trueBasis C * trueDual C = 1 := by
  have hτ (i : Fin n) : (C.estimate i : ℂ) ≠ 0 := by
    exact_mod_cast (chosen_norm_comparison C i (hz i)).1.ne'
  have hPair (i : Fin n) : sourcePairing D (D.μ i) (C.rightCol i) (C.leftRow i) ≠ 0 := by
    apply norm_pos_iff.mp
    exact (pow_pos (inv_pos.mpr (by linarith [D.H_large])) (18 * n)).trans_le
      (selected_true_pairing_lower D i (z i) (hz i) (C.rightRow i) (C.rightCol i)
        (C.leftRow i) (C.leftCol i) (C.rightMax i) (C.leftMax i))
  have hInv : trueDual C * trueBasis C = 1 := by
    ext i j
    have hFactor : (trueDual C * trueBasis C) i j =
        ((C.estimate i : ℂ) / sourcePairing D (D.μ i) (C.rightCol i) (C.leftRow i)) *
          ((sourceLeft D (D.μ i) (C.leftRow i) * sourceRight D (D.μ j) (C.rightCol j)) 0 0) /
          (C.estimate j : ℂ) := by
      simp only [Matrix.mul_apply, trueDual, trueBasis, div_eq_mul_inv,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hFactor]
    by_cases hij : i = j
    · subst j
      rw [show (1 : CMatrix n) i i = 1 by simp]
      rw [show (sourceLeft D (D.μ i) (C.leftRow i) * sourceRight D (D.μ i) (C.rightCol i)) 0 0 =
        sourcePairing D (D.μ i) (C.rightCol i) (C.leftRow i) from rfl]
      field_simp [hτ i, hPair i]
    · rw [cross_pairing_zero D.B D.μ (current_roots_injective D) i j hij]
      · simp [hij]
      · exact (selected_true_eigenvectors D i (z i) (hz i) (C.rightRow i) (C.rightCol i)
          (C.leftRow i) (C.leftCol i) (C.rightMax i) (C.leftMax i)).2.2.2
      · exact (selected_true_eigenvectors D j (z j) (hz j) (C.rightRow j) (C.rightCol j)
          (C.leftRow j) (C.leftCol j) (C.rightMax j) (C.leftMax j)).2.2.1
  exact ⟨hInv, mul_eq_one_comm.mp hInv⟩

theorem estimate_inverse_bound {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (i : Fin n) (hz : ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    (C.estimate i)⁻¹ ≤ 2 * D.H ^ (8 * n) := by
  have h := chosen_norm_comparison C i hz
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hMul := mul_le_mul_of_nonneg_left h.2.1 (pow_nonneg hHp.le (8 * n))
  have hCancel : D.H ^ (8 * n) * (D.H⁻¹ ^ (8 * n) / 2) = 1 / 2 := by
    rw [← mul_div_assoc, ← mul_pow, mul_inv_cancel₀ hHp.ne', one_pow]
  rw [hCancel] at hMul
  rw [← one_div]
  exact (div_le_iff₀ h.1).mpr (by nlinarith)

theorem candidate_column_error {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (i : Fin n) (hz : ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    ‖columnMatrix (candidateBasis C - trueBasis C) i‖ ≤
      2 * D.H ^ (16 * n) * ‖z i - D.μ i‖ := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hτ := (chosen_norm_comparison C i hz).1
  have hEq : columnMatrix (candidateBasis C - trueBasis C) i =
      (C.estimate i : ℂ)⁻¹ • (sourceRight D (z i) (C.rightCol i) -
        sourceRight D (D.μ i) (C.rightCol i)) := by
    ext j k
    fin_cases k
    simp [columnMatrix, candidateBasis, trueBasis, div_eq_mul_inv]
    ring
  rw [hEq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  calc
    _ ≤ (2 * D.H ^ (8 * n)) *
        (D.H ^ (8 * n) * ‖z i - D.μ i‖) :=
      mul_le_mul (estimate_inverse_bound C i hz)
        (source_vector_lipschitz D i (z i) (C.rightCol i) (C.leftRow i) hz)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [show 16 * n = 8 * n + 8 * n by omega, pow_add]; ring

theorem true_dual_row_bound {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (i : Fin n) (hz : ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    ‖rowMatrix (trueDual C) i‖ ≤ 2 * D.H ^ (30 * n) := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hτ := chosen_norm_comparison C i hz
  have hPair := selected_true_pairing_lower D i (z i) hz (C.rightRow i) (C.rightCol i)
    (C.leftRow i) (C.leftCol i) (C.rightMax i) (C.leftMax i)
  have hPairPos : 0 < ‖sourcePairing D (D.μ i) (C.rightCol i) (C.leftRow i)‖ :=
    (pow_pos (inv_pos.mpr hHp) _).trans_le hPair
  have hPairInv : ‖sourcePairing D (D.μ i) (C.rightCol i) (C.leftRow i)‖⁻¹ ≤
      D.H ^ (18 * n) := by
    have h := (inv_le_inv₀ hPairPos (pow_pos (inv_pos.mpr hHp) (18 * n))).mpr hPair
    simpa only [inv_pow, inv_inv] using h
  have hLeft := (source_disk_vector_caps D i (D.μ i) (C.rightCol i) (C.leftRow i)
    (by simp; positivity)).2.1
  have hRow : rowMatrix (trueDual C) i =
      ((C.estimate i : ℂ) / sourcePairing D (D.μ i) (C.rightCol i) (C.leftRow i)) •
        sourceLeft D (D.μ i) (C.leftRow i) := by
    ext k j
    fin_cases k
    change (C.estimate i : ℂ) * sourceLeft D (D.μ i) (C.leftRow i) 0 j /
      sourcePairing D (D.μ i) (C.rightCol i) (C.leftRow i) =
      ((C.estimate i : ℂ) / sourcePairing D (D.μ i) (C.rightCol i) (C.leftRow i)) *
        sourceLeft D (D.μ i) (C.leftRow i) 0 j
    ring
  rw [hRow, norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ.1,
    div_eq_mul_inv]
  calc
    _ ≤ ((2 * D.H ^ (6 * n)) * D.H ^ (18 * n)) * D.H ^ (6 * n) :=
      mul_le_mul (mul_le_mul hτ.2.2.1 hPairInv (by positivity) (by positivity))
        hLeft (norm_nonneg _) (by positivity)
    _ = _ := by rw [show 30 * n = (6 * n + 18 * n) + 6 * n by omega, pow_add, pow_add]; ring

theorem true_dual_norm_bound {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (hz : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    ‖trueDual C‖ ≤ D.H ^ (32 * n) := by
  have hn : 1 ≤ n := by have := D.dimension; omega
  have hHp : 0 < D.H := by linarith [D.H_large]
  calc
    _ ≤ Real.sqrt (frobeniusSquared (trueDual C)) := operatorNorm_le_frobeniusSqrt _
    _ ≤ (n : ℝ) * (2 * D.H ^ (30 * n)) :=
      frobenius_le_dimension_mul_rows hn _ _ (by positivity) (fun i => true_dual_row_bound C i (hz i))
    _ = (2 * (n : ℝ)) * D.H ^ (30 * n) := by ring
    _ ≤ D.H ^ (2 * n) * D.H ^ (30 * n) :=
      mul_le_mul_of_nonneg_right (source_dimension_bound D).2 (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem true_basis_frobenius_bound {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (hz : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    Real.sqrt (frobeniusSquared (trueBasis C)) ≤ D.H ^ (2 * n) := by
  exact (frobenius_le_dimension_mul_columns (by have := D.dimension; omega)
    (trueBasis C) 2 (by norm_num) (fun i => (scaled_column_norms C i (hz i)).2.2.2)).trans
      (by simpa only [mul_comm] using (source_dimension_bound D).2)

theorem source_basis_frobenius_error {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (δ : ℝ) (hδ : 0 ≤ δ)
    (hz : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) (hzδ : ∀ i, ‖z i - D.μ i‖ ≤ δ) :
    Real.sqrt (frobeniusSquared (candidateBasis C - trueBasis C)) ≤ D.H ^ (18 * n) * δ := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  calc
    _ ≤ (n : ℝ) * (2 * D.H ^ (16 * n) * δ) :=
      frobenius_le_dimension_mul_columns (by have := D.dimension; omega) _ _ (by positivity)
        (fun i => (candidate_column_error C i (hz i)).trans
          (mul_le_mul_of_nonneg_left (hzδ i) (by positivity)))
    _ = (2 * (n : ℝ)) * D.H ^ (16 * n) * δ := by ring
    _ ≤ D.H ^ (2 * n) * D.H ^ (16 * n) * δ := by
      gcongr
      exact (source_dimension_bound D).2
    _ = _ := by rw [← pow_add]; congr 2; omega

theorem true_basis_eigen_identity {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (hz : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) :
    D.B * trueBasis C = trueBasis C * Matrix.diagonal D.μ := by
  ext i j
  have hEigen := (selected_true_eigenvectors D j (z j) (hz j) (C.rightRow j) (C.rightCol j)
    (C.leftRow j) (C.leftCol j) (C.rightMax j) (C.leftMax j)).2.2.1
  calc
    _ = (D.B * sourceRight D (D.μ j) (C.rightCol j)) i 0 / (C.estimate j : ℂ) := by
      simp only [Matrix.mul_apply, trueBasis, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by erw [hEigen]; simp [trueBasis, sourceRight, Matrix.mul_diagonal]; ring

theorem node_diagonal_bounds {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hzδ : ∀ i, ‖z i - D.μ i‖ ≤ δ) :
    ‖Matrix.diagonal z‖ ≤ 3 ∧ ‖Matrix.diagonal z - Matrix.diagonal D.μ‖ ≤ δ := by
  constructor
  · rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
    intro i
    calc
      ‖z i‖ = ‖(z i - D.μ i) + D.μ i‖ := by congr 1; ring
      _ ≤ ‖z i - D.μ i‖ + ‖D.μ i‖ := norm_add_le _ _
      _ ≤ 3 := by linarith [hzδ i, current_root_norm D i]
  · have hDiag : Matrix.diagonal z - Matrix.diagonal D.μ = Matrix.diagonal (z - D.μ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hDiag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hδ).mpr hzδ

theorem source_residual_frobenius_bound {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hz : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) (hzδ : ∀ i, ‖z i - D.μ i‖ ≤ δ) :
    Real.sqrt (frobeniusSquared (candidateBasis C * Matrix.diagonal z - D.B * candidateBasis C)) ≤
      D.H ^ (20 * n) * δ := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hH1 : 1 ≤ D.H := by linarith [D.H_large]
  have hDiag := node_diagonal_bounds D z δ hδ hδ1 hzδ
  have hBasis := source_basis_frobenius_error C δ hδ hz hzδ
  have hTrue := true_basis_frobenius_bound C hz
  have hRaw := residual_frobenius_from_basis_and_nodes D.B (trueBasis C) (candidateBasis C)
    (Matrix.diagonal z) (Matrix.diagonal D.μ) (true_basis_eigen_identity C hz)
  have hTwo : D.H ^ (2 * n) ≤ D.H ^ (18 * n) :=
    pow_le_pow_right₀ hH1 (by omega)
  have hSix : (6 : ℝ) ≤ D.H ^ (2 * n) := by
    exact (by linarith [D.H_large] : (6 : ℝ) ≤ D.H).trans
      (by simpa using pow_le_pow_right₀ hH1 (by have := D.dimension; omega : 1 ≤ 2 * n))
  calc
    _ ≤ (3 + 2) * (D.H ^ (18 * n) * δ) + D.H ^ (2 * n) * δ :=
      hRaw.trans (add_le_add
        (mul_le_mul (add_le_add hDiag.1 D.matrixNorm) hBasis (by positivity) (by norm_num))
        (mul_le_mul hTrue hDiag.2 (norm_nonneg _) (by positivity)))
    _ ≤ 6 * D.H ^ (18 * n) * δ := by nlinarith [mul_le_mul_of_nonneg_right hTwo hδ]
    _ ≤ D.H ^ (2 * n) * D.H ^ (18 * n) * δ := by gcongr
    _ = _ := by rw [← pow_add]; congr 2; omega

theorem power_budget_cancel (H η : ℝ) (hH : H ≠ 0) (a c : ℕ) :
    H ^ a * (η * H⁻¹ ^ (a + c)) = η * H⁻¹ ^ c := by
  rw [pow_add]
  calc
    _ = η * (H ^ a * H⁻¹ ^ a) * H⁻¹ ^ c := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hH, one_pow]; ring

theorem source_inverse_power_half {n r s : ℕ} (D : SourceData n r s) (k : ℕ) (hk : 1 ≤ k) :
    D.H⁻¹ ^ k ≤ (1 / 2 : ℝ) := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hInv : D.H⁻¹ ≤ (1 / 2 : ℝ) := by
    simpa only [one_div] using (inv_le_inv₀ hHp (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith [D.H_large] : (2 : ℝ) ≤ D.H)
  have hInv1 : D.H⁻¹ ≤ 1 := by linarith
  exact (pow_le_pow_of_le_one (by positivity) hInv1 hk).trans (by simpa using hInv)

theorem source_radius_100_le_60 {n r s : ℕ} (D : SourceData n r s) (η : ℝ)
    (_hη : 0 ≤ η) (hη1 : η ≤ 1) :
    η * D.H⁻¹ ^ (100 * n) ≤ D.H⁻¹ ^ (60 * n) := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hInv1 : D.H⁻¹ ≤ 1 := by
    simpa only [pow_one] using (source_inverse_power_half D 1 (by omega)).trans
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  calc
    _ ≤ 1 * D.H⁻¹ ^ (100 * n) := mul_le_mul_of_nonneg_right hη1 (by positivity)
    _ ≤ _ := by simpa only [one_mul] using
      pow_le_pow_of_le_one (inv_nonneg.mpr hHp.le) hInv1 (by omega : 60 * n ≤ 100 * n)

/-- A concrete sufficient source accuracy exponent is C=100. The matrices
Xtrue and its actual dual are constructed from selected true eigenvectors.
The inverse and both quantitative engine budgets are conclusions, not inputs. -/
theorem source_explicit_accuracy_correction {n r s : ℕ} {D : SourceData n r s}
    {z : Fin n → ℂ} (C : Choices D z) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hzFine : ∀ i, ‖z i - D.μ i‖ ≤ η * D.H⁻¹ ^ (100 * n)) :
    ∃ W Δ : CMatrix n, candidateBasis C * W = 1 ∧ W * candidateBasis C = 1 ∧
      ‖W‖ ≤ 2 * D.H ^ (32 * n) ∧
      Δ = (candidateBasis C * Matrix.diagonal z - D.B * candidateBasis C) * W ∧
      Real.sqrt (frobeniusSquared Δ) ≤ η ∧
      D.B + Δ = candidateBasis C * Matrix.diagonal z * W ∧
      (D.B + Δ) * candidateBasis C = candidateBasis C * Matrix.diagonal z := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hz : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n) :=
    fun i => (hzFine i).trans (source_radius_100_le_60 D η hη hη1)
  let δ := η * D.H⁻¹ ^ (100 * n)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    exact (source_radius_100_le_60 D η hη hη1).trans
      ((source_inverse_power_half D (60 * n) (by have := D.dimension; omega)).trans (by norm_num))
  have hInverse := true_dual_inverse C hz
  have hV := true_dual_norm_bound C hz
  have hError := source_basis_frobenius_error C δ hδ hz hzFine
  have hResidual := source_residual_frobenius_bound C δ hδ hδ1 hz hzFine
  have hSmall : D.H ^ (32 * n) *
      Real.sqrt (frobeniusSquared (candidateBasis C - trueBasis C)) ≤ 1 / 2 := by
    calc
      _ ≤ D.H ^ (32 * n) * (D.H ^ (18 * n) * δ) :=
        mul_le_mul_of_nonneg_left hError (by positivity)
      _ = η * D.H⁻¹ ^ (50 * n) := by
        dsimp [δ]
        rw [← mul_assoc, ← pow_add, show 32 * n + 18 * n = 50 * n by omega,
          show 100 * n = 50 * n + 50 * n by omega]
        exact power_budget_cancel D.H η hHp.ne' _ _
      _ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul hη1
        (source_inverse_power_half D (50 * n) (by have := D.dimension; omega)) (by positivity) (by norm_num)
      _ = _ := by ring
  have hResidualBudget : Real.sqrt (frobeniusSquared
      (candidateBasis C * Matrix.diagonal z - D.B * candidateBasis C)) ≤ η / (2 * D.H ^ (32 * n)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * D.H ^ (32 * n))).mpr
    calc
      _ ≤ (D.H ^ (20 * n) * δ) * (2 * D.H ^ (32 * n)) :=
        mul_le_mul_of_nonneg_right hResidual (by positivity)
      _ = 2 * (η * D.H⁻¹ ^ (48 * n)) := by
        have hCancel := power_budget_cancel D.H η hHp.ne' (52 * n) (48 * n)
        rw [show 52 * n + 48 * n = 100 * n by omega] at hCancel
        calc
          _ = 2 * (D.H ^ (52 * n) * (η * D.H⁻¹ ^ (100 * n))) := by
            dsimp [δ]
            rw [show 52 * n = 20 * n + 32 * n by omega, pow_add]
            ring
          _ = _ := by rw [hCancel]
      _ ≤ η := by
        have hHalf := mul_le_mul_of_nonneg_left
          (source_inverse_power_half D (48 * n) (by have := D.dimension; omega)) hη
        nlinarith
  obtain ⟨W, hRight, hLeft, hW⟩ := near_basis_inverse_from_frobenius_error
    (trueBasis C) (trueDual C) (candidateBasis C) hInverse.2 hInverse.1
    (D.H ^ (32 * n)) (by positivity) hV hSmall
  refine ⟨W, (candidateBasis C * Matrix.diagonal z - D.B * candidateBasis C) * W,
    hRight, hLeft, hW, rfl, ?_, correction_similarity D.B (candidateBasis C) (Matrix.diagonal z) W hRight,
    correction_exact D.B (candidateBasis C) (Matrix.diagonal z) W hLeft⟩
  have h := correction_frobenius_bound D.B (candidateBasis C) (Matrix.diagonal z) W
    (η / (2 * D.H ^ (32 * n))) (2 * D.H ^ (32 * n)) (by positivity) hResidualBudget hW
  simpa only [div_mul_cancel₀ η (by positivity : 2 * D.H ^ (32 * n) ≠ 0)] using h

theorem source_dyadic_accuracy_correction {n r s : ℕ} {D : SourceData n r s}
    {z : Fin n → ℂ} (C : Choices D z) (b : ℕ)
    (hzFine : ∀ i, ‖z i - D.μ i‖ ≤ ((2 : ℝ) ^ b)⁻¹ * D.H⁻¹ ^ (100 * n)) :
    ∃ W Δ : CMatrix n, candidateBasis C * W = 1 ∧ W * candidateBasis C = 1 ∧
      ‖W‖ ≤ 2 * D.H ^ (32 * n) ∧
      Δ = (candidateBasis C * Matrix.diagonal z - D.B * candidateBasis C) * W ∧
      Real.sqrt (frobeniusSquared Δ) ≤ ((2 : ℝ) ^ b)⁻¹ ∧
      D.B + Δ = candidateBasis C * Matrix.diagonal z * W ∧
      (D.B + Δ) * candidateBasis C = candidateBasis C * Matrix.diagonal z := by
  apply source_explicit_accuracy_correction C ((2 : ℝ) ^ b)⁻¹ (by positivity) _ hzFine
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem source_queries_injective {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i - D.μ i‖ ≤ D.H⁻¹ ^ (60 * n)) : Function.Injective z := by
  have hHp : 0 < D.H := by linarith [D.H_large]
  have hInv0 : 0 < D.H⁻¹ := inv_pos.mpr hHp
  have hInvHalf : D.H⁻¹ < (1 / 2 : ℝ) := by
    simpa only [one_div] using (inv_lt_inv₀ hHp (by norm_num : (0 : ℝ) < 2)).mpr
      (by linarith [D.H_large] : (2 : ℝ) < D.H)
  have hInv1 : D.H⁻¹ ≤ 1 := by linarith
  have hTiny : 2 * D.H⁻¹ ^ (60 * n) < D.H⁻¹ := by
    have hPower : D.H⁻¹ ^ (60 * n) ≤ D.H⁻¹ ^ 2 :=
      pow_le_pow_of_le_one hInv0.le hInv1 (by have := D.dimension; omega)
    have hStrict := mul_lt_mul_of_pos_left hInvHalf hInv0
    nlinarith
  intro i j hij
  by_contra hne
  have hGapPos : 0 < ‖D.μ i - D.μ j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hne (current_roots_injective D he)))
  have hGap : D.H⁻¹ ≤ ‖D.μ i - D.μ j‖ :=
    (inv_le_comm₀ hGapPos hHp).mp (D.gaps i j hne)
  have hNear : ‖D.μ i - D.μ j‖ ≤ 2 * D.H⁻¹ ^ (60 * n) := by
    calc
      _ = ‖(D.μ i - z i) + (z j - D.μ j)‖ := by rw [hij]; congr 1; ring
      _ ≤ ‖D.μ i - z i‖ + ‖z j - D.μ j‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev (D.μ i) (z i)]; linarith [hz i, hz j]
  linarith

end NLASourceDiagonalisationAccuracy

end

/-! Exact monic cancellation and actual quotient/remainder recursion, including padded and empty arrays. -/

noncomputable section

namespace NLAMonicCancellation

open Polynomial

def cancel (f g : Polynomial ℂ) (d shift : ℕ) : Polynomial ℂ :=
  f - monomial shift (f.coeff (shift + d)) * g

theorem cancel_coeff (f g : Polynomial ℂ) (d shift i : ℕ) :
    (cancel f g d shift).coeff (i + shift) =
      f.coeff (i + shift) - f.coeff (shift + d) * g.coeff i := by
  simp only [cancel, coeff_sub, coeff_monomial_mul]

theorem cancel_coeff_below (f g : Polynomial ℂ) (d shift i : ℕ) (hi : i < shift) :
    (cancel f g d shift).coeff i = f.coeff i := by
  rw [cancel, coeff_sub, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp [show ¬shift ≤ i by omega]

theorem cancel_top (f g : Polynomial ℂ) (d shift : ℕ)
    (hg : g.Monic) (hd : g.natDegree = d) :
    (cancel f g d shift).coeff (shift + d) = 0 := by
  have hLead : g.coeff d = 1 := hd ▸ hg.coeff_natDegree
  simpa [Nat.add_comm, hLead] using cancel_coeff f g d shift d

theorem cancel_degree (f g : Polynomial ℂ) (d shift : ℕ)
    (hg : g.Monic) (hd : g.natDegree = d)
    (hf : f.degree < ((shift + d + 1 : ℕ) : WithBot ℕ)) :
    (cancel f g d shift).degree < ((shift + d : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  by_cases hTop : i = shift + d
  · subst i
    exact cancel_top f g d shift hg hd
  · have hi' : shift + d + 1 ≤ i := by omega
    have hF : f.coeff i = 0 := (degree_lt_iff_coeff_zero f _).1 hf i hi'
    have hG : g.coeff (i - shift) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hIndex : i = (i - shift) + shift := by omega
    rw [hIndex, cancel_coeff]
    simpa [← hIndex, hF, hG]

theorem cancel_identity (f g : Polynomial ℂ) (d shift : ℕ) :
    cancel f g d shift + g * monomial shift (f.coeff (shift + d)) = f := by
  unfold cancel
  ring

/-- Each step records one quotient coefficient even when it is zero.
The count is a supplied array bound, not a computed polynomial degree. -/
def divideSteps (g : Polynomial ℂ) (d : ℕ) : ℕ → Polynomial ℂ → Polynomial ℂ × Polynomial ℂ
  | 0, f => (0, f)
  | remaining + 1, f =>
    let qr := divideSteps g d remaining (cancel f g d remaining)
    (monomial remaining (f.coeff (remaining + d)) + qr.1, qr.2)

theorem divideSteps_zero (g f : Polynomial ℂ) (d : ℕ) :
    divideSteps g d 0 f = (0, f) := rfl

theorem divideSteps_succ (g f : Polynomial ℂ) (d remaining : ℕ) :
    divideSteps g d (remaining + 1) f =
      (monomial remaining (f.coeff (remaining + d)) +
          (divideSteps g d remaining (cancel f g d remaining)).1,
        (divideSteps g d remaining (cancel f g d remaining)).2) := rfl

theorem divideSteps_identity (g : Polynomial ℂ) (d remaining : ℕ) (f : Polynomial ℂ) :
    (divideSteps g d remaining f).2 + g * (divideSteps g d remaining f).1 = f := by
  induction remaining generalizing f with
  | zero => simp [divideSteps]
  | succ remaining ih =>
    have h := ih (cancel f g d remaining)
    simp only [divideSteps_succ]
    calc
      _ = (divideSteps g d remaining (cancel f g d remaining)).2 +
          g * (divideSteps g d remaining (cancel f g d remaining)).1 +
          g * monomial remaining (f.coeff (remaining + d)) := by ring
      _ = cancel f g d remaining + g * monomial remaining (f.coeff (remaining + d)) := by rw [h]
      _ = f := cancel_identity f g d remaining

theorem divideSteps_remainder_degree (g : Polynomial ℂ) (d remaining : ℕ)
    (hg : g.Monic) (hd : g.natDegree = d) (f : Polynomial ℂ)
    (hf : f.degree < ((d + remaining : ℕ) : WithBot ℕ)) :
    (divideSteps g d remaining f).2.degree < (d : WithBot ℕ) := by
  induction remaining generalizing f with
  | zero => simpa [divideSteps] using hf
  | succ remaining ih =>
    simp only [divideSteps_succ]
    apply ih
    simpa only [Nat.add_comm remaining d] using
      cancel_degree f g d remaining hg hd (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf)

theorem divideSteps_quotient_degree (g : Polynomial ℂ) (d remaining : ℕ) (f : Polynomial ℂ) :
    (divideSteps g d remaining f).1.degree < (remaining : WithBot ℕ) := by
  induction remaining generalizing f with
  | zero => simp [divideSteps]
  | succ remaining ih =>
    simp only [divideSteps_succ]
    apply (degree_add_le _ _).trans_lt
    apply max_lt_iff.mpr
    constructor
    · exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self remaining)
    · exact (ih _).trans (by exact_mod_cast Nat.lt_succ_self remaining)

theorem divideSteps_eq_actual (g : Polynomial ℂ) (d remaining : ℕ)
    (hg : g.Monic) (hd : g.natDegree = d) (f : Polynomial ℂ)
    (hf : f.degree < ((d + remaining : ℕ) : WithBot ℕ)) :
    (divideSteps g d remaining f).1 = f /ₘ g ∧
      (divideSteps g d remaining f).2 = f %ₘ g := by
  have hDegree := divideSteps_remainder_degree g d remaining hg hd f hf
  have hGdegree : g.degree = (d : WithBot ℕ) := by rw [degree_eq_natDegree hg.ne_zero, hd]
  obtain ⟨hQ, hR⟩ := div_modByMonic_unique (divideSteps g d remaining f).1
    (divideSteps g d remaining f).2 hg
    ⟨divideSteps_identity g d remaining f, by simpa [hGdegree] using hDegree⟩
  exact ⟨hQ.symm, hR.symm⟩

/-- An ordinary array length is sufficient, including N=0 for the zero
polynomial and all leading-zero padding. No true dividend degree is needed. -/
theorem divideSteps_eq_actual_of_array_bound (g : Polynomial ℂ) (d N : ℕ)
    (hg : g.Monic) (hd : g.natDegree = d) (f : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) :
    (divideSteps g d (N - d) f).1 = f /ₘ g ∧
      (divideSteps g d (N - d) f).2 = f %ₘ g := by
  apply divideSteps_eq_actual g d (N - d) hg hd f
  apply hf.trans_le
  exact_mod_cast (show N ≤ d + (N - d) by omega)

theorem divideSteps_zero_dividend (g : Polynomial ℂ) (d remaining : ℕ) :
    divideSteps g d remaining 0 = (0, 0) := by
  induction remaining with
  | zero => rfl
  | succ remaining ih => simp [divideSteps, cancel, ih]

theorem divideSteps_one_divisor (N : ℕ) (f : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) :
    divideSteps (1 : Polynomial ℂ) 0 N f = (f, 0) := by
  obtain ⟨hQ, hR⟩ := divideSteps_eq_actual_of_array_bound 1 0 N monic_one (by simp) f hf
  apply Prod.ext
  · simpa using hQ
  · simpa using hR

end NLAMonicCancellation

end

/-! Actual fixed50-entry monic quotient/remainder program, complete frames and quadratic reference cost. -/

noncomputable section

namespace NLAMonicDivisionMachine

set_option maxRecDepth 8192

open DeterministicSpectralRegularisation NLAMonicCancellation Polynomial

def readComplex (memory : ℕ → ℝ) (base i : ℕ) : ℂ :=
  ⟨memory (base + 2 * i), memory (base + 2 * i + 1)⟩

/-- Inputs N=index0,d=index1, dividend/divisor/quotient bases15/16/17.
Divisor is monic of degree d. Scratch indices are2..10 and reals0..9. -/
def divisionProgram : Program := [
  .indexLiteral 2 1 1,
  .indexLiteral 3 2 2,
  .indexLiteral 8 0 3,
  .indexAdd 4 0 8 4,
  .literal 7 0 5,
  .indexBranchLT 1 4 6 49,
  .indexSub 9 4 2 7,
  .indexSub 9 9 1 8,
  .indexMul 5 3 9 9,
  .indexAdd 5 15 5 10,
  .indexMul 7 3 9 11,
  .indexAdd 7 17 7 12,
  .indexSub 10 4 2 13,
  .indexMul 10 3 10 14,
  .indexAdd 10 15 10 15,
  .read 8 10 16,
  .indexAdd 10 10 2 17,
  .read 9 10 18,
  .write 7 8 19,
  .indexAdd 7 7 2 20,
  .write 7 9 21,
  .indexLiteral 8 0 22,
  .indexAdd 6 16 8 23,
  .indexBranchLT 8 1 24 45,
  .read 0 5 25,
  .indexAdd 5 5 2 26,
  .read 1 5 27,
  .indexSub 5 5 2 28,
  .read 2 6 29,
  .indexAdd 6 6 2 30,
  .read 3 6 31,
  .indexAdd 6 6 2 32,
  .mul 4 8 2 33,
  .mul 5 9 3 34,
  .sub 4 4 5 35,
  .sub 0 0 4 36,
  .mul 4 8 3 37,
  .mul 5 9 2 38,
  .add 4 4 5 39,
  .sub 1 1 4 40,
  .write 5 0 41,
  .indexAdd 5 5 2 42,
  .write 5 1 43,
  .indexAdd 5 5 2 44,
  .indexAdd 8 8 2 23,
  .write 5 7 46,
  .indexAdd 5 5 2 47,
  .write 5 7 48,
  .indexSub 4 4 2 5,
  .halt]

theorem divisionProgram_length : divisionProgram.length = 50 := by decide

theorem divisionProgram_index_writes : programIndexWritesBelow divisionProgram 11 := by
  unfold programIndexWritesBelow
  decide

theorem divisionProgram_real_writes : NLARealRegisterFrames.programRealWritesBelow divisionProgram 10 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem divisionProgram_keeps_count : programKeepsIndex divisionProgram 0 := by
  unfold programKeepsIndex
  decide

theorem divisionProgram_keeps_degree : programKeepsIndex divisionProgram 1 := by
  unfold programKeepsIndex
  decide

def setupState (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update s.indices
      2 1) 3 2) 8 0) 4 (s.indices 0)
    registers := Function.update s.registers 7 0}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute divisionProgram 5 s = some (setupState s) := by
  simp [execute, step, divisionProgram, hpc, setupState]

def loadedState (s : MachineState) : MachineState :=
  {s with
    pc := 32
    indices := Function.update s.indices 6 (s.indices 6 + 2)
    registers := Function.update (Function.update (Function.update (Function.update s.registers
      0 (s.memory (s.indices 5))) 1 (s.memory (s.indices 5 + 1)))
      2 (s.memory (s.indices 6))) 3 (s.memory (s.indices 6 + 1))}

theorem load_execute (s : MachineState) (hpc : s.pc = 24) (hOne : s.indices 2 = 1) :
    execute divisionProgram 8 s = some (loadedState s) := by
  simp [execute, step, divisionProgram, hpc, hOne, loadedState, Function.update_idem,
    Nat.add_assoc]

def fieldState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 4 (s.registers 8 * s.registers 2)
  let re := Function.update re 5 (s.registers 9 * s.registers 3)
  let re := Function.update re 4 (s.registers 8 * s.registers 2 - s.registers 9 * s.registers 3)
  let re := Function.update re 0 (s.registers 0 - (s.registers 8 * s.registers 2 - s.registers 9 * s.registers 3))
  let re := Function.update re 4 (s.registers 8 * s.registers 3)
  let re := Function.update re 5 (s.registers 9 * s.registers 2)
  let re := Function.update re 4 (s.registers 8 * s.registers 3 + s.registers 9 * s.registers 2)
  {s with
    pc := 40
    registers := Function.update re 1
      (s.registers 1 - (s.registers 8 * s.registers 3 + s.registers 9 * s.registers 2))}

theorem field_execute (s : MachineState) (hpc : s.pc = 32) :
    execute divisionProgram 8 s = some (fieldState s) := by
  simp [execute, step, divisionProgram, hpc, fieldState]

def storedState (s : MachineState) : MachineState :=
  {s with
    pc := 44
    indices := Function.update s.indices 5 (s.indices 5 + 2)
    memory := Function.update (Function.update s.memory (s.indices 5) (s.registers 0))
      (s.indices 5 + 1) (s.registers 1)}

theorem store_execute (s : MachineState) (hpc : s.pc = 40) (hOne : s.indices 2 = 1) :
    execute divisionProgram 4 s = some (storedState s) := by
  simp [execute, step, divisionProgram, hpc, hOne, storedState, Nat.add_assoc, Function.update_idem]

def bodyState (s : MachineState) : MachineState := storedState (fieldState (loadedState s))

theorem body_execute (s : MachineState) (hpc : s.pc = 24) (hOne : s.indices 2 = 1) :
    execute divisionProgram 20 s = some (bodyState s) := by
  have hLoad := load_execute s hpc hOne
  have hField := field_execute (loadedState s) rfl
  have hOne' : (fieldState (loadedState s)).indices 2 = 1 := by simpa [fieldState, loadedState] using hOne
  have hStore := store_execute (fieldState (loadedState s)) rfl hOne'
  exact NLAScalarTrialSelector.execute_trans _ 16 4 s (fieldState (loadedState s)) (bodyState s)
    (NLAScalarTrialSelector.execute_trans _ 8 8 s (loadedState s) (fieldState (loadedState s)) hLoad hField) hStore

def factorValue (s : MachineState) : ℂ := ⟨s.registers 8, s.registers 9⟩

theorem bodyState_words (s : MachineState) :
    (bodyState s).memory (s.indices 5) =
        ((readComplex s.memory (s.indices 5) 0) - factorValue s * (readComplex s.memory (s.indices 6) 0)).re ∧
      (bodyState s).memory (s.indices 5 + 1) =
        ((readComplex s.memory (s.indices 5) 0) - factorValue s * (readComplex s.memory (s.indices 6) 0)).im := by
  simp [bodyState, storedState, fieldState, loadedState, readComplex, factorValue,
    Complex.mul_re, Complex.mul_im]

theorem bodyState_memory (s : MachineState) :
    (bodyState s).memory =
      Function.update (Function.update s.memory (s.indices 5)
        ((readComplex s.memory (s.indices 5) 0) - factorValue s * (readComplex s.memory (s.indices 6) 0)).re)
        (s.indices 5 + 1)
        ((readComplex s.memory (s.indices 5) 0) - factorValue s * (readComplex s.memory (s.indices 6) 0)).im := by
  simp [bodyState, storedState, fieldState, loadedState, readComplex, factorValue,
    Complex.mul_re, Complex.mul_im]

theorem bodyState_frames (s : MachineState) :
    (bodyState s).pc = 44 ∧ (bodyState s).indices 5 = s.indices 5 + 2 ∧
      (bodyState s).indices 6 = s.indices 6 + 2 ∧
      (∀ i, i ≠ 5 → i ≠ 6 → (bodyState s).indices i = s.indices i) ∧
      (∀ i, 6 ≤ i → (bodyState s).registers i = s.registers i) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [bodyState, storedState, fieldState, loadedState]
  · simp [bodyState, storedState, fieldState, loadedState]
  · intro i hi5 hi6
    simp [bodyState, storedState, fieldState, loadedState, Function.update_of_ne hi5, Function.update_of_ne hi6]
  · intro i hi
    simp [bodyState, storedState, fieldState, loadedState,
      Function.update_of_ne (by omega : i ≠ 0), Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ 2), Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 4), Function.update_of_ne (by omega : i ≠ 5)]

def eliminationWord (f g : Polynomial ℂ) (shift : ℕ) (c : ℂ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then (f.coeff (shift + i / 2) - c * g.coeff (i / 2)).re
  else (f.coeff (shift + i / 2) - c * g.coeff (i / 2)).im

theorem eliminationWord_even (f g : Polynomial ℂ) (shift i : ℕ) (c : ℂ) :
    eliminationWord f g shift c (2 * i) = (f.coeff (shift + i) - c * g.coeff i).re := by
  simp [eliminationWord, Nat.mul_comm]

theorem eliminationWord_odd (f g : Polynomial ℂ) (shift i : ℕ) (c : ℂ) :
    eliminationWord f g shift c (2 * i + 1) = (f.coeff (shift + i) - c * g.coeff i).im := by
  have hDiv : (2 * i + 1) / 2 = i := by omega
  have hMod : (2 * i + 1) % 2 = 1 := by omega
  simp [eliminationWord, hDiv, hMod]

theorem memoryBlockWrite_pair (memory : ℕ → ℝ) (start j : ℕ) (values : ℕ → ℝ) :
    memoryBlockWrite memory start (2 * (j + 1)) values =
      Function.update (Function.update (memoryBlockWrite memory start (2 * j) values)
        (start + 2 * j) (values (2 * j))) (start + 2 * j + 1) (values (2 * j + 1)) := by
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
    memoryBlockWrite_succ, memoryBlockWrite_succ]
  simp only [Nat.add_assoc]

structure InnerInvariant (initial : MachineState) (start bb d shift : ℕ)
    (f g : Polynomial ℂ) (c : ℂ) (j : ℕ) (s : MachineState) : Prop where
  aPointer : s.indices 5 = start + 2 * j
  bPointer : s.indices 6 = bb + 2 * j
  counter : s.indices 8 = j
  degree : s.indices 1 = d
  one : s.indices 2 = 1
  factor : factorValue s = c
  indices : ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 8 → s.indices i = initial.indices i
  registers : ∀ i, 6 ≤ i → s.registers i = initial.registers i
  memory : s.memory = memoryBlockWrite initial.memory start (2 * j) (eliminationWord f g shift c)

theorem InnerInvariant.pc_update {initial : MachineState} {start bb d shift : ℕ}
    {f g : Polynomial ℂ} {c : ℂ} {j : ℕ} {s : MachineState}
    (h : InnerInvariant initial start bb d shift f g c j s) (pc : ℕ) :
    InnerInvariant initial start bb d shift f g c j {s with pc := pc} :=
  ⟨h.aPointer, h.bPointer, h.counter, h.degree, h.one, h.factor, h.indices, h.registers, h.memory⟩

theorem inner_reads {initial s : MachineState} {start bb d shift j : ℕ}
    {f g : Polynomial ℂ} {c : ℂ} (h : InnerInvariant initial start bb d shift f g c j s)
    (hj : j < d) (hSeparation : start + 2 * d ≤ bb ∨ bb + 2 * d ≤ start)
    (hA : ∀ i < d, readComplex initial.memory start i = f.coeff (shift + i))
    (hB : ∀ i < d, readComplex initial.memory bb i = g.coeff i) :
    readComplex s.memory (s.indices 5) 0 = f.coeff (shift + j) ∧
      readComplex s.memory (s.indices 6) 0 = g.coeff j := by
  have hA0 : s.memory (start + 2 * j) = initial.memory (start + 2 * j) := by
    rw [h.memory]
    exact memoryBlockWrite_outside _ _ _ _ _ (Or.inr (by omega))
  have hA1 : s.memory (start + 2 * j + 1) = initial.memory (start + 2 * j + 1) := by
    rw [h.memory]
    exact memoryBlockWrite_outside _ _ _ _ _ (Or.inr (by omega))
  have hB0 : s.memory (bb + 2 * j) = initial.memory (bb + 2 * j) := by
    rw [h.memory]
    apply memoryBlockWrite_outside
    rcases hSeparation with hs | hs
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hB1 : s.memory (bb + 2 * j + 1) = initial.memory (bb + 2 * j + 1) := by
    rw [h.memory]
    apply memoryBlockWrite_outside
    rcases hSeparation with hs | hs
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  constructor
  · simpa [readComplex, h.aPointer, hA0, hA1] using hA j hj
  · simpa [readComplex, h.bPointer, hB0, hB1] using hB j hj

def incrementedState (s : MachineState) : MachineState :=
  {s with pc := 23, indices := Function.update s.indices 8 (s.indices 8 + 1)}

theorem increment_execute (s : MachineState) (hpc : s.pc = 44) (hOne : s.indices 2 = 1) :
    execute divisionProgram 1 s = some (incrementedState s) := by
  simp [execute, step, divisionProgram, hpc, hOne, incrementedState]

theorem innerInvariant_next {initial s : MachineState} {start bb d shift j : ℕ}
    {f g : Polynomial ℂ} {c : ℂ} (h : InnerInvariant initial start bb d shift f g c j s)
    (hj : j < d) (hSeparation : start + 2 * d ≤ bb ∨ bb + 2 * d ≤ start)
    (hA : ∀ i < d, readComplex initial.memory start i = f.coeff (shift + i))
    (hB : ∀ i < d, readComplex initial.memory bb i = g.coeff i) :
    InnerInvariant initial start bb d shift f g c (j + 1) (incrementedState (bodyState s)) := by
  obtain ⟨hReadA, hReadB⟩ := inner_reads h hj hSeparation hA hB
  obtain ⟨_hpc, hAP, hBP, hI, hR⟩ := bodyState_frames s
  constructor
  · simp only [incrementedState, Function.update_of_ne (by decide : 5 ≠ 8), hAP, h.aPointer]
    omega
  · simp only [incrementedState, Function.update_of_ne (by decide : 6 ≠ 8), hBP, h.bPointer]
    omega
  · simp [incrementedState, hI 8 (by decide) (by decide), h.counter]
  · simpa [incrementedState] using (hI 1 (by decide) (by decide)).trans h.degree
  · simpa [incrementedState] using (hI 2 (by decide) (by decide)).trans h.one
  · simpa [factorValue, incrementedState, hR 8 (by decide), hR 9 (by decide)] using h.factor
  · intro i hi5 hi6 hi8
    simpa [incrementedState, Function.update_of_ne hi8] using
      (hI i hi5 hi6).trans (h.indices i hi5 hi6 hi8)
  · intro i hi
    exact (hR i hi).trans (h.registers i hi)
  · change (bodyState s).memory = _
    rw [bodyState_memory, hReadA, hReadB, h.factor, h.memory, h.aPointer]
    rw [memoryBlockWrite_pair, eliminationWord_even, eliminationWord_odd]

theorem bodyState_pc_update (s : MachineState) (pc : ℕ) :
    bodyState {s with pc := pc} = bodyState s := rfl

/-- Exact loop clock, with genuine loads, complex multiply-subtracts, stores,
address changes and counter instructions, including the last failed guard. -/
theorem inner_loop (initial : MachineState) (start bb d shift : ℕ)
    (f g : Polynomial ℂ) (c : ℂ)
    (hSeparation : start + 2 * d ≤ bb ∨ bb + 2 * d ≤ start)
    (hA : ∀ i < d, readComplex initial.memory start i = f.coeff (shift + i))
    (hB : ∀ i < d, readComplex initial.memory bb i = g.coeff i)
    (remaining j : ℕ) (s : MachineState) (hCount : j + remaining = d)
    (hpc : s.pc = 23) (h : InnerInvariant initial start bb d shift f g c j s) :
    ∃ u, execute divisionProgram (22 * remaining + 1) s = some u ∧ u.pc = 45 ∧
      InnerInvariant initial start bb d shift f g c d u := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = d := by omega
    subst j
    refine ⟨{s with pc := 45}, ?_, rfl, h.pc_update 45⟩
    simp [execute, step, divisionProgram, hpc, h.counter, h.degree]
  | succ remaining ih =>
    have hj : j < d := by omega
    have hGuard : execute divisionProgram 1 s = some {s with pc := 24} := by
      simp [execute, step, divisionProgram, hpc, h.counter, h.degree, hj]
    have hBody : execute divisionProgram 20 {s with pc := 24} = some (bodyState s) := by
      simpa only [bodyState_pc_update] using body_execute {s with pc := 24} rfl h.one
    have hOneBody : (bodyState s).indices 2 = 1 :=
      ((bodyState_frames s).2.2.2.1 2 (by decide) (by decide)).trans h.one
    have hIncrement := increment_execute (bodyState s) rfl hOneBody
    have hNext := innerInvariant_next h hj hSeparation hA hB
    obtain ⟨u, hRun, hExit, hInv⟩ := ih (j + 1) (incrementedState (bodyState s)) (by omega) rfl hNext
    have hPrefix : execute divisionProgram 22 s = some (incrementedState (bodyState s)) :=
      NLAScalarTrialSelector.execute_trans _ 21 1 s (bodyState s) _
        (NLAScalarTrialSelector.execute_trans _ 1 20 s {s with pc := 24} (bodyState s) hGuard hBody) hIncrement
    refine ⟨u, ?_, hExit, hInv⟩
    have hClock : 22 * (remaining + 1) + 1 = 22 + (22 * remaining + 1) := by omega
    rw [hClock]
    exact NLAScalarTrialSelector.execute_trans _ 22 (22 * remaining + 1) s
      (incrementedState (bodyState s)) u hPrefix hRun

def addressReady (s : MachineState) (shift : ℕ) : MachineState :=
  let ix := Function.update s.indices 9 shift
  let ix := Function.update ix 5 (s.indices 15 + 2 * shift)
  let ix := Function.update ix 7 (s.indices 17 + 2 * shift)
  {s with
    pc := 15
    indices := Function.update ix 10 (s.indices 15 + 2 * (s.indices 4 - 1))}

def factorRecorded (s : MachineState) (c : ℂ) : MachineState :=
  {s with
    pc := 21
    indices := Function.update (Function.update s.indices 10 (s.indices 10 + 1)) 7 (s.indices 7 + 1)
    registers := Function.update (Function.update s.registers 8 c.re) 9 c.im
    memory := Function.update (Function.update s.memory (s.indices 7) c.re) (s.indices 7 + 1) c.im}

def roundReset (s : MachineState) : MachineState :=
  {s with
    pc := 23
    indices := Function.update (Function.update s.indices 8 0) 6 (s.indices 16)}

def roundReady (s : MachineState) (shift : ℕ) (c : ℂ) : MachineState :=
  roundReset (factorRecorded (addressReady s shift) c)

theorem address_execute (s : MachineState) (d shift : ℕ)
    (hpc : s.pc = 6) (hOne : s.indices 2 = 1) (hTwo : s.indices 3 = 2)
    (hD : s.indices 1 = d) (hK : s.indices 4 = d + shift + 1) :
    execute divisionProgram 9 s = some (addressReady s shift) := by
  have hTop : d + shift + 1 - 1 = d + shift := by omega
  simp [execute, step, divisionProgram, hpc, hOne, hTwo, hD, hK, hTop,
    addressReady, Function.update_idem, Nat.mul_comm]

theorem factor_record_execute (s : MachineState) (c : ℂ) (hpc : s.pc = 15)
    (hOne : s.indices 2 = 1) (hRe : s.memory (s.indices 10) = c.re)
    (hIm : s.memory (s.indices 10 + 1) = c.im) :
    execute divisionProgram 6 s = some (factorRecorded s c) := by
  simp [execute, step, divisionProgram, hpc, hOne, hRe, hIm, factorRecorded]

theorem round_reset_execute (s : MachineState) (hpc : s.pc = 21) :
    execute divisionProgram 2 s = some (roundReset s) := by
  simp [execute, step, divisionProgram, hpc, roundReset]

/-- The actual outer preparation fetches the current leading coefficient and
records the corresponding quotient coefficient, including when it is zero. -/
theorem round_prepare_execute (s : MachineState) (d shift : ℕ) (c : ℂ)
    (hpc : s.pc = 6) (hOne : s.indices 2 = 1) (hTwo : s.indices 3 = 2)
    (hD : s.indices 1 = d) (hK : s.indices 4 = d + shift + 1)
    (hRe : s.memory (s.indices 15 + 2 * (d + shift)) = c.re)
    (hIm : s.memory (s.indices 15 + 2 * (d + shift) + 1) = c.im) :
    execute divisionProgram 17 s = some (roundReady s shift c) := by
  have hAddress := address_execute s d shift hpc hOne hTwo hD hK
  have hOne' : (addressReady s shift).indices 2 = 1 := by simpa [addressReady] using hOne
  have hReadRe : (addressReady s shift).memory ((addressReady s shift).indices 10) = c.re := by
    simpa [addressReady, hK] using hRe
  have hReadIm : (addressReady s shift).memory ((addressReady s shift).indices 10 + 1) = c.im := by
    simpa [addressReady, hK] using hIm
  have hRecorded := factor_record_execute (addressReady s shift) c rfl hOne' hReadRe hReadIm
  have hReset := round_reset_execute (factorRecorded (addressReady s shift) c) rfl
  exact NLAScalarTrialSelector.execute_trans _ 15 2 s (factorRecorded (addressReady s shift) c) _
    (NLAScalarTrialSelector.execute_trans _ 9 6 s (addressReady s shift) _ hAddress hRecorded) hReset

def roundFinished (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update s.indices 5 (s.indices 5 + 1)) 4 (s.indices 4 - 1)
    memory := Function.update (Function.update s.memory (s.indices 5) 0) (s.indices 5 + 1) 0}

theorem round_finish_execute (s : MachineState) (hpc : s.pc = 45)
    (hOne : s.indices 2 = 1) (hZero : s.registers 7 = 0) :
    execute divisionProgram 4 s = some (roundFinished s) := by
  simp [execute, step, divisionProgram, hpc, hOne, hZero, roundFinished]

theorem readComplex_block_inside (memory : ℕ → ℝ) (start d shift i : ℕ)
    (f g : Polynomial ℂ) (c : ℂ) (hi : i < d) :
    readComplex (memoryBlockWrite memory start (2 * d) (eliminationWord f g shift c)) start i =
      f.coeff (shift + i) - c * g.coeff i := by
  apply Complex.ext
  · change memoryBlockWrite memory start (2 * d) _ (start + 2 * i) = _
    rw [memoryBlockWrite_inside _ _ _ _ _ (by omega), eliminationWord_even]
  · change memoryBlockWrite memory start (2 * d) _ (start + (2 * i + 1)) = _
    rw [memoryBlockWrite_inside _ _ _ _ _ (by omega), eliminationWord_odd]

theorem readComplex_block_outside (memory : ℕ → ℝ) (start count base i : ℕ)
    (values : ℕ → ℝ) (h : base + 2 * i + 1 < start ∨ start + count ≤ base + 2 * i) :
    readComplex (memoryBlockWrite memory start count values) base i = readComplex memory base i := by
  apply Complex.ext
  · change memoryBlockWrite memory start count values (base + 2 * i) = _
    apply memoryBlockWrite_outside
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  · change memoryBlockWrite memory start count values (base + 2 * i + 1) = _
    apply memoryBlockWrite_outside
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

theorem readComplex_update_other (memory : ℕ → ℝ) (base i address : ℕ) (z : ℂ)
    (h : base + 2 * i + 1 < address ∨ address + 1 < base + 2 * i) :
    readComplex (Function.update (Function.update memory address z.re) (address + 1) z.im) base i =
      readComplex memory base i := by
  simp only [readComplex]
  have h0 : base + 2 * i ≠ address := by omega
  have h1 : base + 2 * i ≠ address + 1 := by omega
  have h2 : base + 2 * i + 1 ≠ address := by omega
  have h3 : base + 2 * i + 1 ≠ address + 1 := by omega
  simp [Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3]

theorem readComplex_update_self (memory : ℕ → ℝ) (base i : ℕ) (z : ℂ) :
    readComplex (Function.update (Function.update memory (base + 2 * i) z.re)
      (base + 2 * i + 1) z.im) base i = z := by
  apply Complex.ext <;> simp [readComplex]

/-- Polynomial meaning of the completed in-place cancellation, independently
of the memory outside the affected coefficient range. -/
theorem completed_cancellation_coefficients (memory : ℕ → ℝ) (ab d shift N : ℕ)
    (f g : Polynomial ℂ) (hg : g.Monic) (hd : g.natDegree = d)
    (hWords : ∀ i < N, readComplex memory ab i = f.coeff i) :
    let updated := memoryBlockWrite memory (ab + 2 * shift) (2 * d)
      (eliminationWord f g shift (f.coeff (shift + d)))
    let final := Function.update (Function.update updated (ab + 2 * (shift + d)) 0)
      (ab + 2 * (shift + d) + 1) 0
    ∀ i < N, readComplex final ab i = (cancel f g d shift).coeff i := by
  dsimp only
  intro i hi
  let updated := memoryBlockWrite memory (ab + 2 * shift) (2 * d)
    (eliminationWord f g shift (f.coeff (shift + d)))
  by_cases hTop : i = shift + d
  · subst i
    have hZero := readComplex_update_self updated ab (shift + d) (0 : ℂ)
    simpa [updated, cancel_top f g d shift hg hd] using hZero
  · have hUnchanged : readComplex
        (Function.update (Function.update updated (ab + 2 * (shift + d)) 0)
          (ab + 2 * (shift + d) + 1) 0) ab i = readComplex updated ab i := by
      simpa using readComplex_update_other updated ab i (ab + 2 * (shift + d)) (0 : ℂ)
        (by omega)
    rw [hUnchanged]
    by_cases hLow : i < shift
    · rw [show readComplex updated ab i = readComplex memory ab i from
        readComplex_block_outside memory (ab + 2 * shift) (2 * d) ab i _ (Or.inl (by omega))]
      rw [hWords i hi, cancel_coeff_below f g d shift i hLow]
    · by_cases hHigh : shift + d < i
      · rw [show readComplex updated ab i = readComplex memory ab i from
          readComplex_block_outside memory (ab + 2 * shift) (2 * d) ab i _ (Or.inr (by omega))]
        rw [hWords i hi]
        have hIndex : i = (i - shift) + shift := by omega
        have hGzero : g.coeff (i - shift) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hIndex, cancel_coeff, hGzero, mul_zero, sub_zero]
      · have hOffset : i = shift + (i - shift) := by omega
        have hAddress : ab + 2 * i = (ab + 2 * shift) + 2 * (i - shift) := by omega
        have hRead : readComplex updated ab i =
            readComplex updated (ab + 2 * shift) (i - shift) := by
          simp only [readComplex, hAddress]
        rw [hRead, readComplex_block_inside memory (ab + 2 * shift) d shift (i - shift)
          f g (f.coeff (shift + d)) (by omega)]
        have hIndex : i = (i - shift) + shift := by omega
        simpa only [← hIndex, ← hOffset] using (cancel_coeff f g d shift (i - shift)).symm

theorem roundReady_memory (s : MachineState) (shift : ℕ) (c : ℂ) :
    (roundReady s shift c).memory =
      Function.update (Function.update s.memory (s.indices 17 + 2 * shift) c.re)
        (s.indices 17 + 2 * shift + 1) c.im := by
  simp [roundReady, roundReset, factorRecorded, addressReady]

theorem roundReady_index (s : MachineState) (shift i : ℕ) (c : ℂ)
    (hi5 : i ≠ 5) (hi6 : i ≠ 6) (hi7 : i ≠ 7) (hi8 : i ≠ 8) (hi9 : i ≠ 9) (hi10 : i ≠ 10) :
    (roundReady s shift c).indices i = s.indices i := by
  simp [roundReady, roundReset, factorRecorded, addressReady,
    Function.update_of_ne hi5, Function.update_of_ne hi6, Function.update_of_ne hi7,
    Function.update_of_ne hi8, Function.update_of_ne hi9, Function.update_of_ne hi10]

/-- A complete outer cancellation, including fetch/store of its quotient
coefficient. Its input arrays are ordinary memory and may have leading zeros. -/
theorem round_correct (N remaining d shift ab bb qb : ℕ) (f g : Polynomial ℂ)
    (s : MachineState) (hg : g.Monic) (hd : g.natDegree = d)
    (hShift : shift < remaining) (hSize : d + remaining ≤ N)
    (hAB : ab + 2 * N ≤ bb ∨ bb + 2 * (d + 1) ≤ ab)
    (hAQ : ab + 2 * N ≤ qb ∨ qb + 2 * remaining ≤ ab)
    (hBQ : bb + 2 * (d + 1) ≤ qb ∨ qb + 2 * remaining ≤ bb)
    (hpc : s.pc = 6) (hOne : s.indices 2 = 1) (hTwo : s.indices 3 = 2)
    (hD : s.indices 1 = d) (hK : s.indices 4 = d + shift + 1)
    (hAb : s.indices 15 = ab) (hBb : s.indices 16 = bb) (hQb : s.indices 17 = qb)
    (hZero : s.registers 7 = 0)
    (hA : ∀ i < N, readComplex s.memory ab i = f.coeff i)
    (hB : ∀ i ≤ d, readComplex s.memory bb i = g.coeff i) :
    ∃ u, execute divisionProgram (22 * d + 22) s = some u ∧ u.pc = 5 ∧
      u.indices 4 = d + shift ∧ u.indices 2 = 1 ∧ u.indices 3 = 2 ∧ u.registers 7 = 0 ∧
      (∀ i < N, readComplex u.memory ab i = (cancel f g d shift).coeff i) ∧
      readComplex u.memory qb shift = f.coeff (shift + d) ∧
      (∀ addr, (addr < ab ∨ ab + 2 * N ≤ addr) →
        addr ≠ qb + 2 * shift → addr ≠ qb + 2 * shift + 1 → u.memory addr = s.memory addr) ∧
      (∀ i, 11 ≤ i → u.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → u.registers i = s.registers i) := by
  let c := f.coeff (shift + d)
  have hTopBound : d + shift < N := by omega
  have hTopWords := hA (d + shift) hTopBound
  have hReadRe : s.memory (s.indices 15 + 2 * (d + shift)) = c.re := by
    simpa [readComplex, hAb, c, Nat.add_comm] using congrArg Complex.re hTopWords
  have hReadIm : s.memory (s.indices 15 + 2 * (d + shift) + 1) = c.im := by
    simpa [readComplex, hAb, c, Nat.add_comm] using congrArg Complex.im hTopWords
  let a := roundReady s shift c
  have hPrepare := round_prepare_execute s d shift c hpc hOne hTwo hD hK hReadRe hReadIm
  have hAMemory : a.memory = Function.update (Function.update s.memory (qb + 2 * shift) c.re)
      (qb + 2 * shift + 1) c.im := by simpa [a, hQb] using roundReady_memory s shift c
  have hAReady : ∀ i < N, readComplex a.memory ab i = f.coeff i := by
    intro i hi
    rw [hAMemory, readComplex_update_other s.memory ab i (qb + 2 * shift) c (by
      rcases hAQ with ha | ha
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))]
    exact hA i hi
  have hBReady : ∀ i ≤ d, readComplex a.memory bb i = g.coeff i := by
    intro i hi
    rw [hAMemory, readComplex_update_other s.memory bb i (qb + 2 * shift) c (by
      rcases hBQ with ha | ha
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))]
    exact hB i hi
  have hInv : InnerInvariant a (ab + 2 * shift) bb d shift f g c 0 a := by
    constructor
    · simp [a, roundReady, roundReset, factorRecorded, addressReady, hAb]
    · simp [a, roundReady, roundReset, factorRecorded, addressReady, hBb]
    · simp [a, roundReady, roundReset]
    · simpa [a, roundReady, roundReset, factorRecorded, addressReady] using hD
    · simpa [a, roundReady, roundReset, factorRecorded, addressReady] using hOne
    · simp [a, factorValue, roundReady, roundReset, factorRecorded]
    · intros; rfl
    · intros; rfl
    · simp [memoryBlockWrite_zero]
  have hSep : (ab + 2 * shift) + 2 * d ≤ bb ∨ bb + 2 * d ≤ ab + 2 * shift := by
    rcases hAB with ha | ha
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hLowWords : ∀ i < d, readComplex a.memory (ab + 2 * shift) i = f.coeff (shift + i) := by
    intro i hi
    have hAddr : ab + 2 * shift + 2 * i = ab + 2 * (shift + i) := by omega
    simpa [readComplex, ← hAddr] using hAReady (shift + i) (by omega)
  obtain ⟨b, hInner, hBpc, hInvB⟩ := inner_loop a (ab + 2 * shift) bb d shift f g c
    hSep hLowWords (fun i hi => hBReady i (by omega)) d 0 a (by omega) rfl hInv
  have hBZero : b.registers 7 = 0 := (hInvB.registers 7 (by decide)).trans (by
    simpa [a, roundReady, roundReset, factorRecorded, addressReady] using hZero)
  let u := roundFinished b
  have hFinish := round_finish_execute b hBpc hInvB.one hBZero
  have hRun : execute divisionProgram (22 * d + 22) s = some u := by
    have h := NLAScalarTrialSelector.execute_trans _ (17 + (22 * d + 1)) 4 s b u
      (NLAScalarTrialSelector.execute_trans _ 17 (22 * d + 1) s a b hPrepare hInner) hFinish
    have hClock : 22 * d + 22 = (17 + (22 * d + 1)) + 4 := by omega
    rw [hClock]
    exact h
  have hPointer : b.indices 5 = ab + 2 * (shift + d) := by rw [hInvB.aPointer]; omega
  have hUMemory : u.memory = Function.update (Function.update
      (memoryBlockWrite a.memory (ab + 2 * shift) (2 * d) (eliminationWord f g shift c))
        (ab + 2 * (shift + d)) 0) (ab + 2 * (shift + d) + 1) 0 := by
    simp only [u, roundFinished, hPointer, hInvB.memory]
  have hQReady : readComplex a.memory qb shift = c := by rw [hAMemory]; exact readComplex_update_self _ _ _ _
  have hQInner : readComplex b.memory qb shift = c := by
    rw [hInvB.memory, readComplex_block_outside a.memory (ab + 2 * shift) (2 * d) qb shift _ (by
      rcases hAQ with ha | ha
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))]
    exact hQReady
  refine ⟨u, hRun, rfl, ?_, ?_, ?_, hBZero, ?_, ?_, ?_,
    execute_keeps_large_indices _ 11 _ s u divisionProgram_index_writes hRun,
    NLARealRegisterFrames.execute_keeps_large_reals _ 10 _ s u divisionProgram_real_writes hRun⟩
  · have h4 : b.indices 4 = s.indices 4 := (hInvB.indices 4 (by decide) (by decide) (by decide)).trans
      (roundReady_index s shift 4 c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    simp [u, roundFinished, h4, hK]
  · simpa [u, roundFinished] using hInvB.one
  · have h3 : b.indices 3 = s.indices 3 := (hInvB.indices 3 (by decide) (by decide) (by decide)).trans
      (roundReady_index s shift 3 c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    simpa [u, roundFinished] using h3.trans hTwo
  · intro i hi
    rw [hUMemory]
    exact completed_cancellation_coefficients a.memory ab d shift N f g hg hd hAReady i hi
  · change readComplex (Function.update (Function.update b.memory (b.indices 5) 0) (b.indices 5 + 1) 0) qb shift = c
    rw [hPointer]
    have h := readComplex_update_other b.memory qb shift (ab + 2 * (shift + d)) (0 : ℂ) (by
      rcases hAQ with ha | ha
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
    exact h.trans hQInner
  · intro addr hOutside hQ0 hQ1
    rw [hUMemory]
    have hn0 : addr ≠ ab + 2 * (shift + d) := by rcases hOutside with h | h <;> omega
    have hn1 : addr ≠ ab + 2 * (shift + d) + 1 := by rcases hOutside with h | h <;> omega
    rw [Function.update_of_ne hn1, Function.update_of_ne hn0]
    rw [memoryBlockWrite_outside a.memory (ab + 2 * shift) (2 * d) _ addr (by
      rcases hOutside with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)), hAMemory, Function.update_of_ne hQ1, Function.update_of_ne hQ0]

/-- The descending outer loop writes every quotient coefficient without
assuming initial quotient words, degree discovery or nonzero leading words. -/
theorem outer_loop (N d ab bb qb : ℕ) (g : Polynomial ℂ)
    (hg : g.Monic) (hd : g.natDegree = d)
    (hAB : ab + 2 * N ≤ bb ∨ bb + 2 * (d + 1) ≤ ab)
    (remaining : ℕ) (f : Polynomial ℂ) (s : MachineState)
    (hSize : d + remaining ≤ N)
    (hFdegree : f.degree < ((d + remaining : ℕ) : WithBot ℕ))
    (hAQ : ab + 2 * N ≤ qb ∨ qb + 2 * remaining ≤ ab)
    (hBQ : bb + 2 * (d + 1) ≤ qb ∨ qb + 2 * remaining ≤ bb)
    (hpc : s.pc = 5) (hOne : s.indices 2 = 1) (hTwo : s.indices 3 = 2)
    (hD : s.indices 1 = d) (hK : s.indices 4 = d + remaining)
    (hAb : s.indices 15 = ab) (hBb : s.indices 16 = bb) (hQb : s.indices 17 = qb)
    (hZero : s.registers 7 = 0)
    (hA : ∀ i < N, readComplex s.memory ab i = f.coeff i)
    (hB : ∀ i ≤ d, readComplex s.memory bb i = g.coeff i) :
    ∃ u, execute divisionProgram (remaining * (22 * d + 23) + 1) s = some u ∧ u.pc = 49 ∧
      u.indices 4 = d ∧
      (∀ i < N, readComplex u.memory ab i = (divideSteps g d remaining f).2.coeff i) ∧
      (∀ i < remaining, readComplex u.memory qb i = (divideSteps g d remaining f).1.coeff i) ∧
      (∀ addr, (addr < ab ∨ ab + 2 * N ≤ addr) →
        (addr < qb ∨ qb + 2 * remaining ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ i, 11 ≤ i → u.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → u.registers i = s.registers i) := by
  induction remaining generalizing f s with
  | zero =>
    let u : MachineState := {s with pc := 49}
    have hRun : execute divisionProgram 1 s = some u := by
      simp [execute, step, divisionProgram, hpc, hD, hK, u]
    refine ⟨u, by simpa using hRun, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [u] using hK
    · simpa [u, divideSteps] using hA
    · intro i hi
      omega
    · intros; rfl
    · intros; rfl
    · intros; rfl
  | succ remaining ih =>
    have hGuard : execute divisionProgram 1 s = some {s with pc := 6} := by
      simp [execute, step, divisionProgram, hpc, hD, hK]
    obtain ⟨v, hRound, hVpc, hVk, hVone, hVtwo, hVzero, hVA, hVQ, hVMem, hVI, _hVR⟩ :=
      round_correct N (remaining + 1) d remaining ab bb qb f g {s with pc := 6}
        hg hd (by omega) hSize hAB hAQ hBQ rfl hOne hTwo hD
        (by simpa [Nat.add_assoc] using hK) hAb hBb hQb hZero hA hB
    have hVD : v.indices 1 = d :=
      (execute_keeps_index divisionProgram 1 _ {s with pc := 6} v divisionProgram_keeps_degree hRound).trans hD
    have hVB : ∀ i ≤ d, readComplex v.memory bb i = g.coeff i := by
      intro i hi
      have h0 : v.memory (bb + 2 * i) = s.memory (bb + 2 * i) := by
        apply hVMem
        · rcases hAB with h | h
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
        · rcases hBQ with h | h <;> omega
        · rcases hBQ with h | h <;> omega
      have h1 : v.memory (bb + 2 * i + 1) = s.memory (bb + 2 * i + 1) := by
        apply hVMem
        · rcases hAB with h | h
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
        · rcases hBQ with h | h <;> omega
        · rcases hBQ with h | h <;> omega
      simpa [readComplex, h0, h1] using hB i hi
    have hFnext : (cancel f g d remaining).degree < ((d + remaining : ℕ) : WithBot ℕ) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        cancel_degree f g d remaining hg hd (by
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hFdegree)
    obtain ⟨u, hRest, hUpc, hUk, hUA, hUQ, hUMem, hUI, hUR⟩ :=
      ih (cancel f g d remaining) v (by omega) hFnext
        (by rcases hAQ with h | h; exact Or.inl h; exact Or.inr (by omega))
        (by rcases hBQ with h | h; exact Or.inl h; exact Or.inr (by omega))
        hVpc hVone hVtwo hVD hVk
        ((hVI 15 (by decide)).trans hAb) ((hVI 16 (by decide)).trans hBb)
        ((hVI 17 (by decide)).trans hQb) hVzero hVA hVB
    have hPrefix : execute divisionProgram (1 + (22 * d + 22)) s = some v :=
      NLAScalarTrialSelector.execute_trans _ 1 (22 * d + 22) s {s with pc := 6} v hGuard hRound
    have hRun : execute divisionProgram ((remaining + 1) * (22 * d + 23) + 1) s = some u := by
      have hClock : (remaining + 1) * (22 * d + 23) + 1 =
          (1 + (22 * d + 22)) + (remaining * (22 * d + 23) + 1) := by ring
      rw [hClock]
      exact NLAScalarTrialSelector.execute_trans _ (1 + (22 * d + 22))
        (remaining * (22 * d + 23) + 1) s v u hPrefix hRest
    refine ⟨u, hRun, hUpc, hUk, ?_, ?_, ?_,
      execute_keeps_large_indices _ 11 _ s u divisionProgram_index_writes hRun,
      NLARealRegisterFrames.execute_keeps_large_reals _ 10 _ s u divisionProgram_real_writes hRun⟩
    · simpa only [divideSteps_succ] using hUA
    · intro i hi
      by_cases hTop : i = remaining
      · subst i
        have h0 : u.memory (qb + 2 * remaining) = v.memory (qb + 2 * remaining) := by
          apply hUMem
          · rcases hAQ with h | h
            · exact Or.inr (by omega)
            · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        have h1 : u.memory (qb + 2 * remaining + 1) = v.memory (qb + 2 * remaining + 1) := by
          apply hUMem
          · rcases hAQ with h | h
            · exact Or.inr (by omega)
            · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        have hCurrent : readComplex u.memory qb remaining = f.coeff (remaining + d) := by
          simpa [readComplex, h0, h1] using hVQ
        have hRecZero : (divideSteps g d remaining (cancel f g d remaining)).1.coeff remaining = 0 :=
          coeff_eq_zero_of_degree_lt (divideSteps_quotient_degree g d remaining _)
        simpa [divideSteps_succ, coeff_add, coeff_monomial, hRecZero] using hCurrent
      · have hi' : i < remaining := by omega
        simpa [divideSteps_succ, coeff_add, coeff_monomial, show remaining ≠ i by omega] using hUQ i hi'
    · intro addr hOutA hOutQ
      have hRec := hUMem addr hOutA (by
        rcases hOutQ with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
      exact hRec.trans (hVMem addr hOutA (by rcases hOutQ with h | h <;> omega)
        (by rcases hOutQ with h | h <;> omega))

theorem ordered_intervals {a b la lb : ℕ} (hla : 0 < la) (hlb : 0 < lb)
    (h : Disjoint (Set.Ico a (a + la)) (Set.Ico b (b + lb))) :
    a + la ≤ b ∨ b + lb ≤ a := by
  by_contra hn
  have hlt : b < a + la ∧ a < b + lb := by omega
  have ha : max a b ∈ Set.Ico a (a + la) := by simp only [Set.mem_Ico]; omega
  have hb : max a b ∈ Set.Ico b (b + lb) := by simp only [Set.mem_Ico]; omega
  exact Set.disjoint_left.mp h ha hb

theorem outside_interval {a b la lb addr : ℕ}
    (h : Disjoint (Set.Ico a (a + la)) (Set.Ico b (b + lb)))
    (ha : b ≤ addr) (hb : addr < b + lb) : addr < a ∨ a + la ≤ addr := by
  by_contra hn
  have hIn : addr ∈ Set.Ico a (a + la) := by simp only [Set.mem_Ico]; omega
  exact Set.disjoint_left.mp h hIn ⟨ha, hb⟩

/-- The output words are the actual quotient and remainder, not supplied
certificates. The divisor and every outside word retain their initial values. -/
structure DivisionOutput (N d ab bb qb : ℕ) (p g : Polynomial ℂ)
    (initial final : MachineState) : Prop where
  remainingCounter : final.indices 4 = min N d
  inputCount : final.indices 0 = N
  divisorDegree : final.indices 1 = d
  quotient : ∀ i < N - d, readComplex final.memory qb i = (p /ₘ g).coeff i
  remainder : ∀ i < N, readComplex final.memory ab i = (p %ₘ g).coeff i
  quotientDegree : (p /ₘ g).degree < ((N - d : ℕ) : WithBot ℕ)
  remainderArrayDegree : (p %ₘ g).degree < (N : WithBot ℕ)
  identity : (p %ₘ g) + g * (p /ₘ g) = p
  remainderDegree : (p %ₘ g).degree < (d : WithBot ℕ)
  memory : ∀ addr, (addr < ab ∨ ab + 2 * N ≤ addr) →
    (addr < qb ∨ qb + 2 * (N - d) ≤ addr) → final.memory addr = initial.memory addr
  divisorMemory : ∀ addr, bb ≤ addr → addr < bb + 2 * (d + 1) →
    final.memory addr = initial.memory addr
  indices : ∀ i, 11 ≤ i → final.indices i = initial.indices i
  registers : ∀ i, 10 ≤ i → final.registers i = initial.registers i

/-- Complete fixed50-entry reference division. All guards, arithmetic, loads,
stores, addressing and quotient recording are included in the exact clock. -/
theorem divisionProgram_correct (N d ab bb qb : ℕ) (p g : Polynomial ℂ) (s : MachineState)
    (hg : g.Monic) (hd : g.natDegree = d) (hp : p.degree < (N : WithBot ℕ))
    (hAB : Disjoint (Set.Ico ab (ab + 2 * N)) (Set.Ico bb (bb + 2 * (d + 1))))
    (hAQ : Disjoint (Set.Ico ab (ab + 2 * N)) (Set.Ico qb (qb + 2 * (N - d))))
    (hBQ : Disjoint (Set.Ico bb (bb + 2 * (d + 1))) (Set.Ico qb (qb + 2 * (N - d))))
    (hpc : s.pc = 0) (hN : s.indices 0 = N) (hD : s.indices 1 = d)
    (hAb : s.indices 15 = ab) (hBb : s.indices 16 = bb) (hQb : s.indices 17 = qb)
    (hA : ∀ i < N, readComplex s.memory ab i = p.coeff i)
    (hB : ∀ i ≤ d, readComplex s.memory bb i = g.coeff i) :
    ∃ u, execute divisionProgram ((N - d) * (22 * d + 23) + 6) s = some u ∧
      Halted divisionProgram u ∧ u.pc = 49 ∧ DivisionOutput N d ab bb qb p g s u := by
  let a := setupState s
  have hSetup := setup_execute s hpc
  have hAindices : ∀ i, 11 ≤ i → a.indices i = s.indices i := by
    intro i hi
    simp [a, setupState, Function.update_of_ne (by omega : i ≠ 2),
      Function.update_of_ne (by omega : i ≠ 3), Function.update_of_ne (by omega : i ≠ 4),
      Function.update_of_ne (by omega : i ≠ 8)]
  have hAregisters : ∀ i, 10 ≤ i → a.registers i = s.registers i := by
    intro i hi
    simp [a, setupState, Function.update_of_ne (by omega : i ≠ 7)]
  have hAlgebra := divideSteps_eq_actual_of_array_bound g d N hg hd p hp
  have hCommon : ∃ u, execute divisionProgram ((N - d) * (22 * d + 23) + 6) s = some u ∧
      u.pc = 49 ∧ u.indices 4 = min N d ∧
      (∀ i < N, readComplex u.memory ab i = (p %ₘ g).coeff i) ∧
      (∀ i < N - d, readComplex u.memory qb i = (p /ₘ g).coeff i) ∧
      (∀ addr, (addr < ab ∨ ab + 2 * N ≤ addr) →
        (addr < qb ∨ qb + 2 * (N - d) ≤ addr) → u.memory addr = s.memory addr) ∧
      (∀ i, 11 ≤ i → u.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → u.registers i = s.registers i) := by
    by_cases hSmall : N ≤ d
    · let u : MachineState := {a with pc := 49}
      have hGuard : execute divisionProgram 1 a = some u := by
        simp [execute, step, divisionProgram, a, setupState, hN, hD, hSmall, u]
      have hRun := NLAScalarTrialSelector.execute_trans _ 5 1 s a u hSetup hGuard
      have hRemZero : N - d = 0 := by omega
      have hR : p = p %ₘ g := by simpa [hRemZero, divideSteps] using hAlgebra.2
      refine ⟨u, by simpa [hRemZero] using hRun, rfl, ?_, ?_, ?_, ?_, hAindices, hAregisters⟩
      · simp [u, a, setupState, hN, Nat.min_eq_left hSmall]
      · intro i hi
        exact (hA i hi).trans (congrArg (fun f : Polynomial ℂ => f.coeff i) hR)
      · intro i hi
        omega
      · intros; rfl
    · have hNpos : 0 < N := by omega
      have hQpos : 0 < N - d := by omega
      have hAB' := ordered_intervals (by omega : 0 < 2 * N) (by omega : 0 < 2 * (d + 1)) hAB
      have hAQ' := ordered_intervals (by omega : 0 < 2 * N) (by omega : 0 < 2 * (N - d)) hAQ
      have hBQ' := ordered_intervals (by omega : 0 < 2 * (d + 1)) (by omega : 0 < 2 * (N - d)) hBQ
      have hLength : d + (N - d) = N := by omega
      obtain ⟨u, hLoop, hUpc, hUk, hUA, hUQ, hMem, hI, hR⟩ :=
        outer_loop N d ab bb qb g hg hd hAB' (N - d) p a
          (by omega) (by simpa [hLength] using hp) hAQ' hBQ' rfl
          (by simp [a, setupState]) (by simp [a, setupState])
          (by simpa [a, setupState] using hD) (by simpa [a, setupState, hLength] using hN)
          ((hAindices 15 (by decide)).trans hAb) ((hAindices 16 (by decide)).trans hBb)
          ((hAindices 17 (by decide)).trans hQb) (by simp [a, setupState]) hA hB
      have hRun : execute divisionProgram ((N - d) * (22 * d + 23) + 6) s = some u := by
        have hClock : (N - d) * (22 * d + 23) + 6 = 5 + ((N - d) * (22 * d + 23) + 1) := by omega
        rw [hClock]
        exact NLAScalarTrialSelector.execute_trans _ 5 ((N - d) * (22 * d + 23) + 1) s a u hSetup hLoop
      refine ⟨u, hRun, hUpc, ?_, ?_, ?_, hMem, ?_, ?_⟩
      · simpa [Nat.min_eq_right (by omega : d ≤ N)] using hUk
      · simpa only [hAlgebra.2] using hUA
      · simpa only [hAlgebra.1] using hUQ
      · intro i hi
        exact (hI i hi).trans (hAindices i hi)
      · intro i hi
        exact (hR i hi).trans (hAregisters i hi)
  obtain ⟨u, hRun, hUpc, hUk, hUA, hUQ, hMem, hI, hR⟩ := hCommon
  have hHalt : Halted divisionProgram u := by simp [Halted, hUpc, divisionProgram]
  refine ⟨u, hRun, hHalt, hUpc, ?_⟩
  refine ⟨hUk,
    (execute_keeps_index _ 0 _ s u divisionProgram_keeps_count hRun).trans hN,
    (execute_keeps_index _ 1 _ s u divisionProgram_keeps_degree hRun).trans hD,
    hUQ, hUA, ?_, (degree_modByMonic_le_left (p := p) (q := g)).trans_lt hp,
    modByMonic_add_div p g, ?_, hMem, ?_, hI, hR⟩
  · simpa only [hAlgebra.1] using divideSteps_quotient_degree g d (N - d) p
  · simpa [degree_eq_natDegree hg.ne_zero, hd] using degree_modByMonic_lt p hg
  · intro addr ha hb
    exact hMem addr (outside_interval hAB ha hb) (outside_interval hBQ.symm ha hb)

theorem division_clock_bound (N d : ℕ) :
    (N - d) * (22 * d + 23) + 6 ≤ 29 * (N * (d + 1) + 1) := by
  have hProduct : (N - d) * (22 * d + 23) ≤ N * (23 * (d + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [hProduct, Nat.zero_le (N * (d + 1))]

theorem divisionProgram_in_caller (before after : Program) (stop : Instruction)
    (N d ab bb qb : ℕ) (p g : Polynomial ℂ) (s : MachineState)
    (hg : g.Monic) (hd : g.natDegree = d) (hp : p.degree < (N : WithBot ℕ))
    (hAB : Disjoint (Set.Ico ab (ab + 2 * N)) (Set.Ico bb (bb + 2 * (d + 1))))
    (hAQ : Disjoint (Set.Ico ab (ab + 2 * N)) (Set.Ico qb (qb + 2 * (N - d))))
    (hBQ : Disjoint (Set.Ico bb (bb + 2 * (d + 1))) (Set.Ico qb (qb + 2 * (N - d))))
    (hpc : s.pc = before.length) (hN : s.indices 0 = N) (hD : s.indices 1 = d)
    (hAb : s.indices 15 = ab) (hBb : s.indices 16 = bb) (hQb : s.indices 17 = qb)
    (hA : ∀ i < N, readComplex s.memory ab i = p.coeff i)
    (hB : ∀ i ≤ d, readComplex s.memory bb i = g.coeff i) :
    ∃ u, execute (embedProgram before divisionProgram after stop)
        ((N - d) * (22 * d + 23) + 6) s = some u ∧
      (embedProgram before divisionProgram after stop)[u.pc]? = some stop ∧
      u.pc = before.length + 49 ∧ DivisionOutput N d ab bb qb p g s u := by
  obtain ⟨u, hRun, hHalt, hPc, hOut⟩ :=
    divisionProgram_correct N d ab bb qb p g {s with pc := 0}
      hg hd hp hAB hAQ hBQ rfl hN hD hAb hBb hQb hA hB
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length + 0} = s
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before divisionProgram after stop
    ((N - d) * (22 * d + 23) + 6) {s with pc := 0} u hRun
  rw [hStart] at hAll
  refine ⟨relocateState before.length u, hAll,
    embedProgram_halt_target before divisionProgram after stop u hHalt,
    congrArg (before.length + ·) hPc, ?_⟩
  exact ⟨hOut.remainingCounter, hOut.inputCount, hOut.divisorDegree, hOut.quotient,
    hOut.remainder, hOut.quotientDegree, hOut.remainderArrayDegree,
    hOut.identity, hOut.remainderDegree, hOut.memory,
    hOut.divisorMemory, hOut.indices, hOut.registers⟩

end NLAMonicDivisionMachine

end

/-! Exact fixed-integer-node recursive Toom algebra, padding and explicitly abstract recurrence; uniform RAM refinement separate. -/

noncomputable section

namespace NLAFixedArityToom

open Polynomial Matrix
open scoped BigOperators

def integerNode {N : ℕ} (i : Fin N) : ℂ := i.val

theorem integerNode_injective (N : ℕ) : Function.Injective (@integerNode N) := by
  intro i j h
  apply Fin.ext
  change (i.val : ℂ) = (j.val : ℂ) at h
  exact_mod_cast h

theorem integerNode_sub_ne_zero {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    integerNode i - integerNode j ≠ 0 :=
  sub_ne_zero.mpr (fun h => hij (integerNode_injective N h))

def interpolationWeight {N : ℕ} (v : Fin N → ℂ) (i j : Fin N) : ℂ :=
  (Lagrange.basis Finset.univ v j).coeff i

theorem interpolationWeight_monomial {N : ℕ} (v : Fin N → ℂ)
    (hv : Function.Injective v) (i a : Fin N) :
    ∑ j, interpolationWeight v i j * v j ^ a.val = if a = i then 1 else 0 := by
  have hDegree : (monomial a.val (1 : ℂ)).degree <
      (Finset.univ : Finset (Fin N)).card := by
    simpa using a.isLt
  have h := Lagrange.eq_interpolate (f := monomial a.val (1 : ℂ))
    (s := Finset.univ) (v := v) (fun _ _ _ _ h => hv h) hDegree
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff i.val) h
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.eval_monomial, mul_one, coeff_monomial] at hc
  simpa only [interpolationWeight, mul_comm, mul_one, Fin.ext_iff] using hc.symm

def evaluateVector {N : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : Fin N → ℂ) (a : Fin N → V) (j : Fin N) : V :=
  ∑ i, (v j ^ i.val) • a i

def interpolateVector {N : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : Fin N → ℂ) (values : Fin N → V) (i : Fin N) : V :=
  ∑ j, interpolationWeight v i j • values j

/-- Scalar Lagrange identities reconstruct coefficients in any complex module,
in particular polynomials, without a rational-function coefficient extension. -/
theorem interpolate_evaluate {N : ℕ} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (v : Fin N → ℂ) (hv : Function.Injective v) (a : Fin N → V) :
    interpolateVector v (evaluateVector v a) = a := by
  funext i
  simp only [interpolateVector, evaluateVector, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, interpolationWeight_monomial v hv]
  simp

theorem ofFn_rebuild_of_degree {R : Type*} [Semiring R] [DecidableEq R]
    (p : Polynomial R) (N : ℕ) (hDegree : p.degree < N) :
    Polynomial.ofFn N (fun i => p.coeff i.val) = p := by
  ext i
  by_cases hi : i < N
  · simp [hi]
  · have hCoeff : p.coeff i = 0 := coeff_eq_zero_of_degree_lt
      (hDegree.trans_le (by exact_mod_cast Nat.le_of_not_gt hi))
    simp [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi), hCoeff]

def joinOuter (d : ℕ) : Polynomial (Polynomial ℂ) →+* Polynomial ℂ :=
  Polynomial.evalRingHom ((X : Polynomial ℂ) ^ d)

def chunk (p : Polynomial ℂ) (d i : ℕ) : Polynomial ℂ :=
  Polynomial.ofFn d (fun j => p.coeff (d * i + j.val))

theorem chunk_degree_lt (p : Polynomial ℂ) (d i : ℕ) : (chunk p d i).degree < d :=
  Polynomial.ofFn_degree_lt _

theorem joinOuter_ofFn {k : ℕ} (d : ℕ) (a : Fin k → Polynomial ℂ) :
    joinOuter d (Polynomial.ofFn k a) = ∑ i, X ^ (d * i.val) * a i := by
  rw [Polynomial.ofFn_eq_sum_monomial, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [joinOuter, Polynomial.eval_monomial, pow_mul, mul_comm]

theorem join_chunks (p : Polynomial ℂ) (k d : ℕ) (hDegree : p.degree < k * d) :
    joinOuter d (Polynomial.ofFn k (fun i => chunk p d i.val)) = p := by
  rw [joinOuter_ofFn]
  conv_rhs => rw [← ofFn_rebuild_of_degree p (k * d) hDegree,
    Polynomial.ofFn_eq_sum_monomial]
  calc
    _ = ∑ i : Fin k, ∑ j : Fin d, monomial (d * i.val + j.val)
        (p.coeff (d * i.val + j.val)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [chunk, Polynomial.ofFn_eq_sum_monomial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_add]
      ring
    _ = _ := by
      simpa [Fintype.sum_prod_type, finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using
        (Equiv.sum_comp (finProdFinEquiv : Fin k × Fin d ≃ Fin (k * d))
          (fun i : Fin (k * d) => monomial i.val (p.coeff i.val)))

def blockEvaluation {k : ℕ} (v : ℂ) (a : Fin k → Polynomial ℂ) : Polynomial ℂ :=
  (Polynomial.ofFn k a).eval (C v)

theorem eval_scalar_ofFn {N : ℕ} (v : ℂ) (a : Fin N → Polynomial ℂ) :
    (Polynomial.ofFn N a).eval (C v) = ∑ i, (v ^ i.val) • a i := by
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Polynomial.eval_monomial, Algebra.smul_def, mul_comm]

theorem product_outer_degree {k : ℕ} (hk : 1 ≤ k) (a b : Fin k → Polynomial ℂ) :
    (Polynomial.ofFn k a * Polynomial.ofFn k b).natDegree < 2 * k - 1 := by
  have ha := Polynomial.ofFn_natDegree_lt hk a
  have hb := Polynomial.ofFn_natDegree_lt hk b
  have h : (Polynomial.ofFn k a * Polynomial.ofFn k b).natDegree ≤
      (Polynomial.ofFn k a).natDegree + (Polynomial.ofFn k b).natDegree := Polynomial.natDegree_mul_le
  omega

def productBlocks {k : ℕ} (a b : Fin k → Polynomial ℂ) : Fin (2 * k - 1) → Polynomial ℂ :=
  fun i => (Polynomial.ofFn k a * Polynomial.ofFn k b).coeff i.val

theorem point_products_eq_evaluated_blocks {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (2 * k - 1) → ℂ) (a b : Fin k → Polynomial ℂ) :
    (fun j => blockEvaluation (v j) a * blockEvaluation (v j) b) =
      evaluateVector v (productBlocks a b) := by
  funext j
  change (Polynomial.ofFn k a).eval (C (v j)) * (Polynomial.ofFn k b).eval (C (v j)) = _
  rw [← Polynomial.eval_mul]
  have hActual : Polynomial.ofFn (2 * k - 1) (productBlocks a b) =
      Polynomial.ofFn k a * Polynomial.ofFn k b := by
    apply ofFn_rebuild_of_degree
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast product_outer_degree hk a b)
  rw [← hActual, eval_scalar_ofFn]
  rfl

def combineProducts (k d : ℕ) (values : Fin (2 * k - 1) → Polynomial ℂ) : Polynomial ℂ :=
  joinOuter d (Polynomial.ofFn (2 * k - 1) (interpolateVector integerNode values))

/-- One exact Toom step for any actual block polynomials. The recursive product
values are multiplied at distinct integer nodes and explicitly interpolated. -/
theorem combineProducts_exact {k : ℕ} (hk : 1 ≤ k) (d : ℕ)
    (a b : Fin k → Polynomial ℂ) :
    combineProducts k d (fun j => blockEvaluation (integerNode j) a * blockEvaluation (integerNode j) b) =
      joinOuter d (Polynomial.ofFn k a) * joinOuter d (Polynomial.ofFn k b) := by
  rw [combineProducts, point_products_eq_evaluated_blocks hk,
    interpolate_evaluate integerNode (integerNode_injective _)]
  rw [← map_mul]
  congr 1
  apply ofFn_rebuild_of_degree
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast product_outer_degree hk a b)

theorem blockEvaluation_degree_lt {k : ℕ} (v : ℂ) (a : Fin k → Polynomial ℂ)
    (d : ℕ) (ha : ∀ i, (a i).degree < d) : (blockEvaluation v a).degree < d := by
  rw [blockEvaluation, eval_scalar_ofFn]
  apply (Polynomial.degree_lt_iff_coeff_zero _ d).mpr
  intro j hj
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.coeff_eq_zero_of_degree_lt
    ((ha i).trans_le (by exact_mod_cast hj)), smul_zero]

/-- Recursive Toom product on a power-of-radix padded input size. Padding and
uniform memory execution are separate refinements, not hidden hypotheses. -/
def fixedToom (k : ℕ) : ℕ → Polynomial ℂ → Polynomial ℂ → Polynomial ℂ
  | 0, p, q => C (p.coeff 0 * q.coeff 0)
  | l + 1, p, q =>
    let d := k ^ l
    let a : Fin k → Polynomial ℂ := fun i => chunk p d i.val
    let b : Fin k → Polynomial ℂ := fun i => chunk q d i.val
    combineProducts k d (fun j => fixedToom k l
      (blockEvaluation (integerNode j) a) (blockEvaluation (integerNode j) b))

theorem fixedToom_correct (k : ℕ) (hk : 1 ≤ k) (l : ℕ) (p q : Polynomial ℂ)
    (hp : p.degree < k ^ l) (hq : q.degree < k ^ l) : fixedToom k l p q = p * q := by
  induction l generalizing p q with
  | zero =>
    have hp' : C (p.coeff 0) = p := by
      simpa [Polynomial.ofFn_eq_sum_monomial] using ofFn_rebuild_of_degree p 1 (by simpa using hp)
    have hq' : C (q.coeff 0) = q := by
      simpa [Polynomial.ofFn_eq_sum_monomial] using ofFn_rebuild_of_degree q 1 (by simpa using hq)
    simpa only [fixedToom, Polynomial.C_mul, hp', hq']
  | succ l ih =>
    let d := k ^ l
    let a : Fin k → Polynomial ℂ := fun i => chunk p d i.val
    let b : Fin k → Polynomial ℂ := fun i => chunk q d i.val
    have hValues : (fun j : Fin (2 * k - 1) => fixedToom k l
        (blockEvaluation (integerNode j) a) (blockEvaluation (integerNode j) b)) =
        (fun j => blockEvaluation (integerNode j) a * blockEvaluation (integerNode j) b) := by
      funext j
      exact ih _ _ (blockEvaluation_degree_lt _ a d (fun i => chunk_degree_lt p d i.val))
        (blockEvaluation_degree_lt _ b d (fun i => chunk_degree_lt q d i.val))
    change combineProducts k d (fun j => fixedToom k l
      (blockEvaluation (integerNode j) a) (blockEvaluation (integerNode j) b)) = _
    rw [hValues, combineProducts_exact hk]
    have hpd : p.degree < k * d := by simpa [d, pow_succ, mul_comm] using hp
    have hqd : q.degree < k * d := by simpa [d, pow_succ, mul_comm] using hq
    rw [join_chunks p k d hpd, join_chunks q k d hqd]

def paddingLevel (k count : ℕ) : ℕ := Nat.clog k count

def paddedCount (k count : ℕ) : ℕ := k ^ paddingLevel k count

theorem count_le_paddedCount (k count : ℕ) (hk : 2 ≤ k) : count ≤ paddedCount k count :=
  Nat.le_pow_clog hk count

theorem paddedCount_lt_radix_mul (k count : ℕ) (hk : 2 ≤ k) :
    paddedCount k count < k * max 1 count := by
  by_cases hCount : count ≤ 1
  · simp only [paddedCount, paddingLevel, Nat.clog_of_right_le_one hCount, pow_zero]
    simpa [Nat.max_eq_left hCount] using (by omega : 1 < k)
  · have hn : 1 < count := by omega
    have hLevel := Nat.clog_pos (by omega : 1 < k) hn
    have hPower := Nat.pow_pred_clog_lt_self (by omega : 1 < k) hn
    simp only [Nat.pred_eq_sub_one] at hPower
    rw [Nat.max_eq_right (by omega : 1 ≤ count)]
    unfold paddedCount paddingLevel
    rw [show Nat.clog k count = (Nat.clog k count - 1) + 1 by omega, pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hPower (by omega : 0 < k)

def paddedToom (k count : ℕ) (p q : Polynomial ℂ) : Polynomial ℂ :=
  fixedToom k (paddingLevel k count) p q

/-- The padded algorithm covers empty input counts as well as arbitrary
leading zero padding. The count, rather than natDegree, is its size input. -/
theorem paddedToom_correct (k K L : ℕ) (hk : 2 ≤ k) (p q : Polynomial ℂ)
    (hp : p.degree < K) (hq : q.degree < L) : paddedToom k (max K L) p q = p * q := by
  apply fixedToom_correct k (by omega)
  · exact hp.trans_le (by exact_mod_cast (Nat.le_max_left K L).trans (count_le_paddedCount k (max K L) hk))
  · exact hq.trans_le (by exact_mod_cast (Nat.le_max_right K L).trans (count_le_paddedCount k (max K L) hk))

/-- The generic linear-overhead recurrence to be instantiated by the future
RAM stage-cost proof. This definition itself is not an execute-cost theorem. -/
def linearRecurrence (k c : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => (k + (k - 1)) * linearRecurrence k c l + c * k ^ (l + 1)

theorem linearRecurrence_balance (k c l : ℕ) :
    (k - 1) * linearRecurrence k c l + c * k ^ (l + 1) =
      (k - 1 + c * k) * (k + (k - 1)) ^ l := by
  induction l with
  | zero => simp [linearRecurrence]
  | succ l ih =>
    simp only [linearRecurrence]
    calc
      _ = (k + (k - 1)) * ((k - 1) * linearRecurrence k c l + c * k ^ (l + 1)) := by
        rw [pow_succ k (l + 1)]
        ring
      _ = (k + (k - 1)) * ((k - 1 + c * k) * (k + (k - 1)) ^ l) := by rw [ih]
      _ = _ := by rw [pow_succ]; ring

theorem linearRecurrence_bound (k c l : ℕ) (hk : 2 ≤ k) :
    linearRecurrence k c l ≤ (c * k + 1) * (2 * k - 1) ^ l := by
  have hd : 1 ≤ k - 1 := by omega
  have hq : k + (k - 1) = 2 * k - 1 := by omega
  have h := linearRecurrence_balance k c l
  rw [hq] at h
  have hCoeff : k - 1 + c * k ≤ (k - 1) * (c * k + 1) := by
    calc
      _ ≤ k - 1 + (k - 1) * (c * k) :=
        Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (c * k) hd) _
      _ = _ := by ring
  have hMain : (k - 1) * linearRecurrence k c l ≤
      (k - 1) * ((c * k + 1) * (2 * k - 1) ^ l) := by
    calc
      _ ≤ (k - 1) * linearRecurrence k c l + c * k ^ (l + 1) := Nat.le_add_right _ _
      _ = _ := h
      _ ≤ ((k - 1) * (c * k + 1)) * (2 * k - 1) ^ l :=
        Nat.mul_le_mul_right _ hCoeff
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (by omega : 0 < k - 1)).mp
    (by simpa only [mul_comm] using hMain)

theorem nested_pow_swap (a b c : ℕ) : (a ^ b) ^ c = (a ^ c) ^ b := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  exact Nat.mul_comm b c

/-- Exact integer-powered exponent estimate. At M=100000 the leaf count has
exponent at most1+1/100000. No logarithm or real-power operation is executed. -/
theorem fixed_radix_leaf_power_bound (M l : ℕ) :
    (((2 * (2 ^ M) - 1) ^ l) ^ M : ℕ) ≤ ((2 ^ M) ^ l) ^ (M + 1) := by
  let k : ℕ := 2 ^ M
  have hBase : (2 * k - 1) ^ M ≤ k ^ (M + 1) := by
    calc
      _ ≤ (2 * k) ^ M := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = k ^ (M + 1) := by
        rw [mul_pow]
        change k * k ^ M = k ^ (M + 1)
        rw [pow_succ]
        exact Nat.mul_comm _ _
  calc
    _ = ((2 * k - 1) ^ M) ^ l := nested_pow_swap _ _ _
    _ ≤ (k ^ (M + 1)) ^ l := Nat.pow_le_pow_left hBase _
    _ = _ := nested_pow_swap _ _ _

end NLAFixedArityToom

end

/-! Actual fixed19-entry ordinary-memory positive-stride complex coefficient gather with linear charged cost. -/

noncomputable section

namespace NLAToomStridedGather

open DeterministicSpectralRegularisation NLARealRegisterFrames

def complexWord (memory : ℕ → ℝ) (base i : ℕ) : ℂ :=
  ⟨memory (base + 2 * i), memory (base + 2 * i + 1)⟩

/-- index0=count;16=source;17=destination;20=positive complex-coefficient stride.
All other indices at least7 and all reals at least1 are caller state. -/
def gatherProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexLiteral 4 2 3,
  .indexMul 6 20 4 4,
  .indexSub 6 6 4 5,
  .indexAdd 3 16 1 6,
  .indexAdd 5 17 1 7,
  .indexBranchLT 1 0 8 18,
  .read 0 3 9,
  .write 5 0 10,
  .indexAdd 3 3 2 11,
  .indexAdd 5 5 2 12,
  .read 0 3 13,
  .write 5 0 14,
  .indexAdd 3 3 2 15,
  .indexAdd 5 5 2 16,
  .indexAdd 3 3 6 17,
  .indexAdd 1 1 2 7,
  .halt]

theorem gatherProgram_length : gatherProgram.length = 19 := by decide

def gatheredWord (memory : ℕ → ℝ) (source stride a : ℕ) : ℝ :=
  memory (source + 2 * stride * (a / 2) + a % 2)

theorem gatheredWord_even (memory : ℕ → ℝ) (source stride j : ℕ) :
    gatheredWord memory source stride (2 * j) = memory (source + 2 * stride * j) := by
  have hDiv : 2 * j / 2 = j := by omega
  have hMod : 2 * j % 2 = 0 := by omega
  simp [gatheredWord, hDiv, hMod]

theorem gatheredWord_odd (memory : ℕ → ℝ) (source stride j : ℕ) :
    gatheredWord memory source stride (2 * j + 1) = memory (source + 2 * stride * j + 1) := by
  have hDiv : (2 * j + 1) / 2 = j := by omega
  have hMod : (2 * j + 1) % 2 = 1 := by omega
  simp [gatheredWord, hDiv, hMod]

def gatherRound (s : MachineState) (x y : ℝ) : MachineState :=
  {s with pc := 17
          registers := Function.update s.registers 0 y
          indices := Function.update (Function.update s.indices 3
            (s.indices 3 + 2 + s.indices 6)) 5 (s.indices 5 + 2)
          memory := Function.update (Function.update s.memory (s.indices 5) x) (s.indices 5 + 1) y}

theorem gather_body_execute (s : MachineState) (x y : ℝ) (hpc : s.pc = 8)
    (hOne : s.indices 2 = 1) (hRe : s.memory (s.indices 3) = x)
    (hIm : s.memory (s.indices 3 + 1) = y) (hApart : s.indices 3 + 1 ≠ s.indices 5) :
    execute gatherProgram 9 s = some (gatherRound s x y) := by
  simp [execute, step, gatherProgram, gatherRound, hpc, hOne, hRe, hIm, hApart,
    Function.update_idem, Nat.add_assoc]
  funext r
  by_cases hr3 : r = 3 <;> by_cases hr5 : r = 5 <;> simp_all

structure GatherInv (count source destination stride : ℕ) (memory : ℕ → ℝ)
    (j : ℕ) (s : MachineState) : Prop where
  sourcePointer : s.indices 3 = source + 2 * stride * j
  destinationPointer : s.indices 5 = destination + 2 * j
  stepSize : s.indices 6 = 2 * stride - 2
  words : s.memory = memoryBlockWrite memory destination (2 * j)
    (gatheredWord memory source stride)

theorem gather_loop (count source destination stride : ℕ) (memory : ℕ → ℝ)
    (hStride : 1 ≤ stride)
    (hSeparate : destination + 2 * count ≤ source ∨ source + 2 * stride * count ≤ destination)
    (s : MachineState) (hpc : s.pc = 7) (hZero : s.indices 1 = 0)
    (hCount : s.indices 0 = count) (hOne : s.indices 2 = 1)
    (hInv : GatherInv count source destination stride memory 0 s) :
    ∃ t final, execute gatherProgram t s = some final ∧ final.pc = 18 ∧
      final.memory = memoryBlockWrite memory destination (2 * count)
        (gatheredWord memory source stride) ∧ t ≤ 11 * count + 1 := by
  have hBody : ∀ (j : ℕ) (a : MachineState), j < count → a.pc = 7 → a.indices 1 = j →
      a.indices 0 = count → a.indices 2 = 1 → GatherInv count source destination stride memory j a →
      ∃ (t : ℕ) (b : MachineState), execute gatherProgram t {a with pc := 8} = some b ∧
        t ≤ 9 ∧ b.pc = 17 ∧ b.indices 1 = j ∧ b.indices 0 = count ∧ b.indices 2 = 1 ∧
        GatherInv count source destination stride memory (j + 1) (countedLoopBump b 1 2 7) := by
    intro j a hj hpa hca hna hoa ha
    have hSourceBound : 2 * stride * j + 1 < 2 * stride * count := by
      have hMul := Nat.mul_le_mul_left (2 * stride) (Nat.succ_le_of_lt hj)
      nlinarith
    have hRe : a.memory (a.indices 3) = memory (source + 2 * stride * j) := by
      rw [ha.sourcePointer, ha.words]
      exact memoryBlockWrite_outside memory destination (2 * j)
        (gatheredWord memory source stride) _ (by omega)
    have hIm : a.memory (a.indices 3 + 1) = memory (source + 2 * stride * j + 1) := by
      rw [ha.sourcePointer, ha.words]
      exact memoryBlockWrite_outside memory destination (2 * j)
        (gatheredWord memory source stride) _ (by omega)
    have hApart : a.indices 3 + 1 ≠ a.indices 5 := by
      rw [ha.sourcePointer, ha.destinationPointer]
      omega
    let b := gatherRound a (memory (source + 2 * stride * j))
      (memory (source + 2 * stride * j + 1))
    have he : execute gatherProgram 9 {a with pc := 8} = some b := by
      simpa only [b, gatherRound] using gather_body_execute {a with pc := 8} _ _ rfl hoa hRe hIm hApart
    refine ⟨9, b, he, le_rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [b, gatherRound] using hca
    · simpa [b, gatherRound] using hna
    · simpa [b, gatherRound] using hoa
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 3 = _
        simp only [Function.update_of_ne (by decide : (3 : ℕ) ≠ 1), b, gatherRound,
          Function.update_of_ne (by decide : (3 : ℕ) ≠ 5), Function.update_self]
        rw [ha.sourcePointer, ha.stepSize]
        have hStep : 2 + (2 * stride - 2) = 2 * stride := by omega
        calc
          source + 2 * stride * j + 2 + (2 * stride - 2) = source + 2 * stride * j + 2 * stride := by omega
          _ = _ := by ring
      · simp [b, gatherRound, countedLoopBump, ha.destinationPointer]
        omega
      · simpa [b, gatherRound, countedLoopBump] using ha.stepSize
      · change Function.update (Function.update a.memory (a.indices 5)
            (memory (source + 2 * stride * j))) (a.indices 5 + 1)
            (memory (source + 2 * stride * j + 1)) = _
        rw [ha.words, ha.destinationPointer, show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
          memoryBlockWrite_succ, memoryBlockWrite_succ, gatheredWord_even, gatheredWord_odd]
        simp only [Nat.add_assoc]
  obtain ⟨t, final, he, hp, hc, hn, ho, hi, ht⟩ :=
    countedLoop_execution gatherProgram 1 0 2 7 8 17 18 count 9 (by omega) (by omega)
      rfl rfl (GatherInv count source destination stride memory) hBody
      count 0 s (by omega) hpc hZero hCount hOne hInv
  exact ⟨t, final, he, hp, hi.words, by omega⟩

def gatherReady (s : MachineState) (source destination stride : ℕ) : MachineState :=
  {s with pc := 7
          indices := Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update s.indices 1 0) 2 1) 4 2)
              6 (2 * stride - 2)) 3 source) 5 destination}

theorem gather_setup (s : MachineState) (source destination stride : ℕ) (hpc : s.pc = 0)
    (hSource : s.indices 16 = source) (hDestination : s.indices 17 = destination)
    (hStride : s.indices 20 = stride) :
    execute gatherProgram 7 s = some (gatherReady s source destination stride) := by
  simp [execute, step, gatherProgram, gatherReady, hpc, hSource, hDestination, hStride, Nat.mul_comm]

theorem gather_index_writes : programIndexWritesBelow gatherProgram 7 := by
  unfold programIndexWritesBelow
  decide

theorem gather_keeps_count : programKeepsIndex gatherProgram 0 := by
  unfold programKeepsIndex
  decide

theorem gather_real_writes : programRealWritesBelow gatherProgram 1 := by
  unfold programRealWritesBelow
  decide

/-- A fixed19-entry actual-memory gather, including setup, all word accesses,
guards and pointer/counter updates. No strided-copy witness is supplied. -/
theorem gatherProgram_correct (count source destination stride : ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = count) (hSource : s.indices 16 = source)
    (hDestination : s.indices 17 = destination) (hStride : s.indices 20 = stride)
    (hStridePos : 1 ≤ stride)
    (hSeparate : destination + 2 * count ≤ source ∨ source + 2 * stride * count ≤ destination) :
    ∃ t final, execute gatherProgram t s = some final ∧ Halted gatherProgram final ∧
      final.pc = 18 ∧
      (∀ i < count, complexWord final.memory destination i = complexWord s.memory source (stride * i)) ∧
      (∀ a, a < destination ∨ destination + 2 * count ≤ a → final.memory a = s.memory a) ∧
      final.indices 0 = count ∧ (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 1 ≤ r → final.registers r = s.registers r) ∧ t ≤ 11 * count + 8 := by
  let ready := gatherReady s source destination stride
  have hi : GatherInv count source destination stride s.memory 0 ready := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ready, gatherReady, memoryBlockWrite_zero]
  obtain ⟨t, final, he, hp, hm, ht⟩ := gather_loop count source destination stride s.memory
    hStridePos hSeparate ready rfl (by simp [ready, gatherReady])
    (by simpa [ready, gatherReady] using hCount) (by simp [ready, gatherReady]) hi
  have heFull : execute gatherProgram (7 + t) s = some final := by
    rw [execute_add, gather_setup s source destination stride hpc hSource hDestination hStride,
      Option.bind_some]
    exact he
  refine ⟨7 + t, final, heFull, by simp [Halted, hp, gatherProgram], hp, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro i hi
    apply Complex.ext
    · change final.memory (destination + 2 * i) = s.memory (source + 2 * (stride * i))
      rw [hm, memoryBlockWrite_inside s.memory destination (2 * count)
        (gatheredWord s.memory source stride) (2 * i) (by omega), gatheredWord_even]
      congr 1
      ring
    · change final.memory (destination + 2 * i + 1) = s.memory (source + 2 * (stride * i) + 1)
      rw [hm, show destination + 2 * i + 1 = destination + (2 * i + 1) by omega,
        memoryBlockWrite_inside s.memory destination (2 * count)
        (gatheredWord s.memory source stride) (2 * i + 1) (by omega), gatheredWord_odd]
      congr 1
      ring
  · intro a ha
    rw [hm]
    exact memoryBlockWrite_outside s.memory destination (2 * count)
      (gatheredWord s.memory source stride) a ha
  · exact (execute_keeps_index gatherProgram 0 (7 + t) s final gather_keeps_count heFull).trans hCount
  · exact execute_keeps_large_indices gatherProgram 7 (7 + t) s final gather_index_writes heFull
  · exact execute_keeps_large_reals gatherProgram 1 (7 + t) s final gather_real_writes heFull

theorem gatherProgram_in_caller (before after : Program) (stop : Instruction)
    (count source destination stride : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = count) (hSource : s.indices 16 = source)
    (hDestination : s.indices 17 = destination) (hStride : s.indices 20 = stride)
    (hStridePos : 1 ≤ stride)
    (hSeparate : destination + 2 * count ≤ source ∨ source + 2 * stride * count ≤ destination) :
    ∃ t final, execute (embedProgram before gatherProgram after stop) t s = some final ∧
      (embedProgram before gatherProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 18 ∧
      (∀ i < count, complexWord final.memory destination i = complexWord s.memory source (stride * i)) ∧
      (∀ a, a < destination ∨ destination + 2 * count ≤ a → final.memory a = s.memory a) ∧
      final.indices 0 = count ∧ (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 1 ≤ r → final.registers r = s.registers r) ∧ t ≤ 11 * count + 8 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hp, hWords, hOutside, hN, hIndices, hRegisters, ht⟩ :=
    gatherProgram_correct count source destination stride initial rfl hCount hSource
      hDestination hStride hStridePos hSeparate
  have hStart : relocateState before.length initial = s := by
    cases s
    simp_all only [initial, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length final, ?_, ?_, ?_, hWords, hOutside, hN, hIndices, hRegisters, ht⟩
  · have h := embedProgram_execute before gatherProgram after stop t initial final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before gatherProgram after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLAToomStridedGather

end

/-! Exact seven-product block identity and padded recursive matrix product; schedule-only arithmetic count, not a uniform RAM cost. -/

noncomputable section

namespace NLAStrassenMatrix

open Matrix DeterministicSpectralRegularisation
open scoped Classical

abbrev BlockMatrix (m : ℕ) := Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ

/-- The eight output additions reuse the seven previously computed products. -/
def assembleSeven {m : ℕ} (P₁ P₂ P₃ P₄ P₅ P₆ P₇ : CMatrix m) : BlockMatrix m :=
  Matrix.fromBlocks (P₁ + P₄ - P₅ + P₇) (P₃ + P₅) (P₂ + P₄) (P₁ - P₂ + P₃ + P₆)

/-- Strassen's identity is valid for noncommuting square matrix blocks. -/
theorem seven_product_block_identity {m : ℕ} (A B C D E F G H : CMatrix m) :
    assembleSeven ((A + D) * (E + H)) ((C + D) * E) (A * (F - H))
      (D * (G - E)) ((A + B) * H) ((C - A) * (E + F)) ((B - D) * (G + H)) =
      Matrix.fromBlocks A B C D * Matrix.fromBlocks E F G H := by
  rw [Matrix.fromBlocks_multiply]
  dsimp [assembleSeven]
  congr 1 <;> noncomm_ring

/-- One shared seven-call level. Its multiplication operation is a parameter
only so the concrete recursive algorithm can supply its smaller calls. -/
def sevenProducts {m : ℕ} (mul : CMatrix m → CMatrix m → CMatrix m)
    (A B : BlockMatrix m) : BlockMatrix m :=
  let A₁₁ := A.toBlocks₁₁
  let A₁₂ := A.toBlocks₁₂
  let A₂₁ := A.toBlocks₂₁
  let A₂₂ := A.toBlocks₂₂
  let B₁₁ := B.toBlocks₁₁
  let B₁₂ := B.toBlocks₁₂
  let B₂₁ := B.toBlocks₂₁
  let B₂₂ := B.toBlocks₂₂
  let P₁ := mul (A₁₁ + A₂₂) (B₁₁ + B₂₂)
  let P₂ := mul (A₂₁ + A₂₂) B₁₁
  let P₃ := mul A₁₁ (B₁₂ - B₂₂)
  let P₄ := mul A₂₂ (B₂₁ - B₁₁)
  let P₅ := mul (A₁₁ + A₁₂) B₂₂
  let P₆ := mul (A₂₁ - A₁₁) (B₁₁ + B₁₂)
  let P₇ := mul (A₁₂ - A₂₂) (B₂₁ + B₂₂)
  assembleSeven P₁ P₂ P₃ P₄ P₅ P₆ P₇

theorem sevenProducts_mul {m : ℕ} (A B : BlockMatrix m) :
    sevenProducts (fun X Y => X * Y) A B = A * B := by
  unfold sevenProducts
  rw [seven_product_block_identity, Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_toBlocks]

def dyadicEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ]; omega))

def splitDyadic (k : ℕ) (A : CMatrix (2 ^ (k + 1))) : BlockMatrix (2 ^ k) :=
  A.submatrix (dyadicEquiv k) (dyadicEquiv k)

def joinDyadic (k : ℕ) (A : BlockMatrix (2 ^ k)) : CMatrix (2 ^ (k + 1)) :=
  A.submatrix (dyadicEquiv k).symm (dyadicEquiv k).symm

theorem join_split (k : ℕ) (A : CMatrix (2 ^ (k + 1))) : joinDyadic k (splitDyadic k A) = A := by
  ext i j
  simp [joinDyadic, splitDyadic, Matrix.submatrix]

theorem split_mul (k : ℕ) (A B : CMatrix (2 ^ (k + 1))) :
    splitDyadic k (A * B) = splitDyadic k A * splitDyadic k B :=
  (Matrix.submatrix_mul_equiv A B (dyadicEquiv k) (dyadicEquiv k) (dyadicEquiv k)).symm

/-- A concrete recursion: only the order-one leaves use scalar multiplication.
The seven recursive products at every level are shared by the output blocks. -/
def dyadicStrassen : (k : ℕ) → CMatrix (2 ^ k) → CMatrix (2 ^ k) → CMatrix (2 ^ k)
  | 0, A, B => fun i j => A i 0 * B 0 j
  | k + 1, A, B => joinDyadic k (sevenProducts (dyadicStrassen k) (splitDyadic k A) (splitDyadic k B))

theorem dyadicStrassen_correct (k : ℕ) (A B : CMatrix (2 ^ k)) :
    dyadicStrassen k A B = A * B := by
  induction k with
  | zero =>
    ext i j
    simp [dyadicStrassen, Matrix.mul_apply]
  | succ k ih =>
    have hFun : dyadicStrassen k = (fun X Y => X * Y) := by
      funext X Y
      exact ih X Y
    rw [dyadicStrassen, hFun, sevenProducts_mul, ← split_mul, join_split]

def paddingEquiv (n N : ℕ) (h : n ≤ N) : Fin n ⊕ Fin (N - n) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

/-- Ordinary zero extension. Its index embedding preserves original values. -/
def zeroPad (n N : ℕ) (h : n ≤ N) (A : CMatrix n) : CMatrix N :=
  (Matrix.fromBlocks A 0 0 (0 : CMatrix (N - n))).submatrix
    (paddingEquiv n N h).symm (paddingEquiv n N h).symm

def crop (n N : ℕ) (h : n ≤ N) (A : CMatrix N) : CMatrix n :=
  A.submatrix (fun i => paddingEquiv n N h (Sum.inl i)) (fun i => paddingEquiv n N h (Sum.inl i))

theorem crop_zeroPad (n N : ℕ) (h : n ≤ N) (A : CMatrix n) : crop n N h (zeroPad n N h A) = A := by
  ext i j
  simp [crop, zeroPad, Matrix.submatrix]

theorem zeroPad_mul (n N : ℕ) (h : n ≤ N) (A B : CMatrix n) :
    zeroPad n N h A * zeroPad n N h B = zeroPad n N h (A * B) := by
  unfold zeroPad
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

def paddedOrder (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n

theorem le_paddedOrder (n : ℕ) : n ≤ paddedOrder n := Nat.le_pow_clog (by decide) n

theorem paddedOrder_lt_twice (n : ℕ) : paddedOrder n < 2 * max 1 n := by
  by_cases hn : n ≤ 1
  · simp only [paddedOrder, Nat.clog_of_right_le_one hn, pow_zero]
    omega
  · have hn1 : 1 < n := by omega
    have hk := Nat.clog_pos (by decide : 1 < 2) hn1
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn1
    simp only [Nat.pred_eq_sub_one] at hp
    rw [Nat.max_eq_right (by omega : 1 ≤ n)]
    unfold paddedOrder
    rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ]
    omega

/-- A padded recursive multiplication algorithm for every dimension. The
padding exponent is computed from n, not supplied by an external witness. -/
def paddedStrassen (n : ℕ) (A B : CMatrix n) : CMatrix n :=
  crop n (paddedOrder n) (le_paddedOrder n)
    (dyadicStrassen (Nat.clog 2 n)
      (zeroPad n (paddedOrder n) (le_paddedOrder n) A)
      (zeroPad n (paddedOrder n) (le_paddedOrder n) B))

theorem paddedStrassen_correct (n : ℕ) (A B : CMatrix n) : paddedStrassen n A B = A * B := by
  have h : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  change crop n (2 ^ Nat.clog 2 n) h
    (dyadicStrassen (Nat.clog 2 n) (zeroPad n (2 ^ Nat.clog 2 n) h A)
      (zeroPad n (2 ^ Nat.clog 2 n) h B)) = A * B
  rw [dyadicStrassen_correct, zeroPad_mul, crop_zeroPad]

/-- Arithmetic schedule only: six real operations per complex scalar product,
18 shared complex block additions per level, two real operations per entry.
Address operations, loads/stores, padding and machine control are not counted
by this intermediate mathematical definition. -/
def arithmeticWork : ℕ → ℕ
  | 0 => 6
  | k + 1 => 7 * arithmeticWork k + 36 * (2 ^ k) ^ 2

theorem two_pow_square (k : ℕ) : ((2 : ℕ) ^ k) ^ 2 = 4 ^ k := by
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  rfl

theorem arithmeticWork_balance (k : ℕ) : arithmeticWork k + 12 * 4 ^ k = 18 * 7 ^ k := by
  induction k with
  | zero => norm_num [arithmeticWork]
  | succ k ih =>
    rw [arithmeticWork, two_pow_square, pow_succ, pow_succ]
    omega

theorem arithmeticWork_bound (k : ℕ) : arithmeticWork k ≤ 18 * 7 ^ k := by
  have h := arithmeticWork_balance k
  omega

end NLAStrassenMatrix

end

/-! Actual fixed19/20-entry Nat-word decoder with no floor/index-conversion oracle, complete caller frames and logarithmic charged cost. -/

noncomputable section

namespace NLANaturalDecoder

open DeterministicSpectralRegularisation
open scoped Classical

/-- A fixed decoder from an exact nonnegative integer field word to an index.
It uses no floor, integer division or conversion from a field word to an index. -/
def decoderProgram : Program := [
  .literal 1 1 1,
  .literal 2 2 2,
  .indexLiteral 0 0 3,
  .indexLiteral 1 0 4,
  .indexLiteral 2 0 5,
  .indexLiteral 3 1 6,
  .indexLiteral 4 2 7,
  .branchLT 0 1 10 8,
  .add 1 1 1 9,
  .indexAdd 0 0 3 7,
  .indexBranchLT 2 0 11 18,
  .div 3 1 2 12,
  .indexMul 1 1 4 13,
  .branchLT 0 3 16 14,
  .sub 0 0 3 15,
  .indexAdd 1 1 3 16,
  .copy 1 3 17,
  .indexSub 0 0 3 10,
  .halt]

theorem decoderProgram_length : decoderProgram.length = 19 := by decide

def widthReady (s : MachineState) : MachineState :=
  {s with
    pc := 7
    registers := Function.update (Function.update s.registers 1 1) 2 2
    indices := Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 0 0) 1 0) 2 0) 3 1) 4 2}

def widthDoubled (s : MachineState) : MachineState :=
  {s with
    pc := 7
    registers := Function.update s.registers 1 (s.registers 1 + s.registers 1)
    indices := Function.update s.indices 0 (s.indices 0 + 1)}

def lowBit (s : MachineState) (remaining : ℕ) : MachineState :=
  {s with
    pc := 10
    registers := Function.update (Function.update s.registers 3 (s.registers 1 / 2)) 1 (s.registers 1 / 2)
    indices := Function.update (Function.update s.indices 1 (2 * s.indices 1)) 0 remaining}

def highBit (s : MachineState) (remaining : ℕ) : MachineState :=
  {s with
    pc := 10
    registers := Function.update (Function.update (Function.update s.registers 3 (s.registers 1 / 2))
      0 (s.registers 0 - s.registers 1 / 2)) 1 (s.registers 1 / 2)
    indices := Function.update (Function.update s.indices 1 (2 * s.indices 1 + 1)) 0 remaining}

theorem width_setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute decoderProgram 7 s = some (widthReady s) := by
  simp [execute, step, decoderProgram, hpc, widthReady]

theorem width_double_execute (s : MachineState) (hpc : s.pc = 7)
    (hOne : s.indices 3 = 1) (hNeed : ¬s.registers 0 < s.registers 1) :
    execute decoderProgram 3 s = some (widthDoubled s) := by
  simp [execute, step, decoderProgram, hpc, hOne, hNeed, widthDoubled]

theorem lowBit_execute (s : MachineState) (remaining : ℕ) (hpc : s.pc = 10)
    (hFuel : s.indices 0 = remaining + 1) (hZero : s.indices 2 = 0)
    (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2) (hRealTwo : s.registers 2 = 2)
    (hLow : s.registers 0 < s.registers 1 / 2) :
    execute decoderProgram 6 s = some (lowBit s remaining) := by
  simp [execute, step, decoderProgram, hpc, hFuel, hZero, hOne, hTwo, hRealTwo, hLow,
    lowBit, Nat.mul_comm, Function.update_idem]

theorem highBit_execute (s : MachineState) (remaining : ℕ) (hpc : s.pc = 10)
    (hFuel : s.indices 0 = remaining + 1) (hZero : s.indices 2 = 0)
    (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2) (hRealTwo : s.registers 2 = 2)
    (hHigh : ¬s.registers 0 < s.registers 1 / 2) :
    execute decoderProgram 8 s = some (highBit s remaining) := by
  simp [execute, step, decoderProgram, hpc, hFuel, hZero, hOne, hTwo, hRealTwo, hHigh,
    highBit, Nat.mul_comm, Function.update_idem]

/-- Public low-bit reconstruction identity, usable by other bit consumers. -/
theorem msb_low_step (q x : ℝ) (accum remaining : ℕ)
    (hEq : q = (accum : ℝ) * 2 ^ (remaining + 1) + x)
    (hNonneg : 0 ≤ x) (hLow : x < 2 ^ remaining) :
    q = ((2 * accum : ℕ) : ℝ) * 2 ^ remaining + x ∧ 0 ≤ x ∧ x < 2 ^ remaining := by
  refine ⟨?_, hNonneg, hLow⟩
  push_cast
  rw [pow_succ] at hEq
  nlinarith

/-- Public high-bit reconstruction/range identity, usable by exponentiation. -/
theorem msb_high_step (q x : ℝ) (accum remaining : ℕ)
    (hEq : q = (accum : ℝ) * 2 ^ (remaining + 1) + x)
    (hUpper : x < 2 ^ (remaining + 1)) (hHigh : 2 ^ remaining ≤ x) :
    q = ((2 * accum + 1 : ℕ) : ℝ) * 2 ^ remaining + (x - 2 ^ remaining) ∧
      0 ≤ x - 2 ^ remaining ∧ x - 2 ^ remaining < 2 ^ remaining := by
  push_cast
  rw [pow_succ] at hEq hUpper
  constructor
  · nlinarith
  · constructor <;> linarith

structure CommonData (initial : MachineState) (indices : ℕ → ℕ) (registers memory : ℕ → ℝ) : Prop where
  zero : indices 2 = 0
  one : indices 3 = 1
  two : indices 4 = 2
  realTwo : registers 2 = 2
  metadata : ∀ i, 5 ≤ i → indices i = initial.indices i
  highRegisters : ∀ i, 4 ≤ i → registers i = initial.registers i
  memoryFrame : memory = initial.memory

abbrev Common (initial s : MachineState) : Prop := CommonData initial s.indices s.registers s.memory

theorem common_transfer (initial s t : MachineState) (h : Common initial s)
    (hi : ∀ i, 2 ≤ i → t.indices i = s.indices i)
    (hr : ∀ i, i = 2 ∨ 4 ≤ i → t.registers i = s.registers i)
    (hm : t.memory = s.memory) : Common initial t := by
  refine ⟨(hi 2 (by omega)).trans h.zero, (hi 3 (by omega)).trans h.one,
    (hi 4 (by omega)).trans h.two, (hr 2 (Or.inl rfl)).trans h.realTwo, ?_, ?_, hm.trans h.memoryFrame⟩
  · intro i hi5; exact (hi i (by omega)).trans (h.metadata i hi5)
  · intro i hi4; exact (hr i (Or.inr hi4)).trans (h.highRegisters i hi4)

structure WidthData (q : ℕ) (initial : MachineState) (j : ℕ)
    (indices : ℕ → ℕ) (registers memory : ℕ → ℝ) : Prop
    extends CommonData initial indices registers memory where
  encoded : registers 0 = (q : ℝ)
  width : registers 1 = (2 : ℝ) ^ j
  fuel : indices 0 = j
  accum : indices 1 = 0

abbrev WidthInv (q : ℕ) (initial : MachineState) (j : ℕ) (s : MachineState) : Prop :=
  WidthData q initial j s.indices s.registers s.memory

theorem widthReady_invariant (q : ℕ) (s : MachineState) (hInput : s.registers 0 = (q : ℝ)) :
    WidthInv q s 0 (widthReady s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [widthReady]
    · simp [widthReady]
    · simp [widthReady]
    · simp [widthReady]
    · intro i hi; simp only [widthReady]; repeat rw [Function.update_of_ne (by omega)]
    · intro i hi; simp only [widthReady]; repeat rw [Function.update_of_ne (by omega)]
  · simpa [widthReady] using hInput
  · simp [widthReady]
  · simp [widthReady]
  · simp [widthReady]

theorem widthDoubled_invariant (q j : ℕ) (initial s : MachineState) (h : WidthInv q initial j s) :
    WidthInv q initial (j + 1) (widthDoubled s) := by
  have hc : Common initial (widthDoubled s) := by
    apply common_transfer initial s (widthDoubled s) h.toCommonData
    · intro i hi; simp [widthDoubled, Function.update_of_ne (by omega : i ≠ 0)]
    · intro i hi
      have hn : i ≠ 1 := by omega
      simp [widthDoubled, Function.update_of_ne hn]
    · rfl
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · simpa [widthDoubled] using h.encoded
  · change s.registers 1 + s.registers 1 = _
    rw [h.width, pow_succ]
    ring
  · simpa [widthDoubled] using h.fuel
  · simpa [widthDoubled] using h.accum

theorem width_limit (q : ℕ) : q < 2 ^ Nat.clog 2 (q + 1) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (q + 1)
  omega

theorem width_before (q j : ℕ) (hj : j < Nat.clog 2 (q + 1)) : 2 ^ j ≤ q := by
  have h := Nat.pow_lt_of_lt_clog hj
  omega

/-- The least sufficient real width is obtained by actual doubling. -/
theorem width_loop (q : ℕ) (initial : MachineState) (remaining j : ℕ) (s : MachineState)
    (hSum : j + remaining = Nat.clog 2 (q + 1)) (hpc : s.pc = 7) (h : WidthInv q initial j s) :
    ∃ final : MachineState, execute decoderProgram (3 * remaining + 1) s = some final ∧
      final.pc = 10 ∧ WidthInv q initial (Nat.clog 2 (q + 1)) final := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = Nat.clog 2 (q + 1) := by omega
    have hStop : s.registers 0 < s.registers 1 := by
      rw [h.encoded, h.width, hj]
      exact_mod_cast width_limit q
    refine ⟨{s with pc := 10}, ?_, rfl, ?_⟩
    · simp [execute, step, decoderProgram, hpc, hStop]
    · change WidthInv q initial (Nat.clog 2 (q + 1)) s
      simpa only [hj] using h
  | succ remaining ih =>
    have hj : j < Nat.clog 2 (q + 1) := by omega
    have hNeed : ¬s.registers 0 < s.registers 1 := by
      rw [h.encoded, h.width]
      apply not_lt_of_ge
      exact_mod_cast width_before q j hj
    have he := width_double_execute s hpc h.one hNeed
    obtain ⟨final, hf, hp, hi⟩ := ih (j + 1) (widthDoubled s) (by omega) rfl
      (widthDoubled_invariant q j initial s h)
    refine ⟨final, ?_, hp, hi⟩
    rw [show 3 * (remaining + 1) + 1 = 3 + (3 * remaining + 1) by omega,
      execute_add, he, Option.bind_some]
    exact hf

structure BitData (q : ℕ) (initial : MachineState) (remaining : ℕ)
    (indices : ℕ → ℕ) (registers memory : ℕ → ℝ) : Prop
    extends CommonData initial indices registers memory where
  fuel : indices 0 = remaining
  width : registers 1 = (2 : ℝ) ^ remaining
  reconstruction : (q : ℝ) = (indices 1 : ℝ) * registers 1 + registers 0
  lower : 0 ≤ registers 0
  upper : registers 0 < (2 : ℝ) ^ remaining

abbrev BitInv (q : ℕ) (initial : MachineState) (remaining : ℕ) (s : MachineState) : Prop :=
  BitData q initial remaining s.indices s.registers s.memory

theorem width_to_bits (q : ℕ) (initial s : MachineState)
    (h : WidthInv q initial (Nat.clog 2 (q + 1)) s) :
    BitInv q initial (Nat.clog 2 (q + 1)) s := by
  refine ⟨h.toCommonData, h.fuel, h.width, ?_, ?_, ?_⟩
  · rw [h.accum, Nat.cast_zero, zero_mul, zero_add, h.encoded]
  · rw [h.encoded]; positivity
  · rw [h.encoded]
    exact_mod_cast width_limit q

theorem lowBit_invariant (q remaining : ℕ) (initial s : MachineState)
    (h : BitInv q initial (remaining + 1) s) (hLow : s.registers 0 < s.registers 1 / 2) :
    BitInv q initial remaining (lowBit s remaining) := by
  have hHalf : s.registers 1 / 2 = (2 : ℝ) ^ remaining := by rw [h.width, pow_succ]; ring
  have hEq : (q : ℝ) = (s.indices 1 : ℝ) * 2 ^ (remaining + 1) + s.registers 0 := by
    simpa only [h.width] using h.reconstruction
  have hp := msb_low_step (q : ℝ) (s.registers 0) (s.indices 1) remaining hEq h.lower
    (hLow.trans_eq hHalf)
  have hc : Common initial (lowBit s remaining) := by
    apply common_transfer initial s (lowBit s remaining) h.toCommonData
    · intro i hi
      simp only [lowBit]
      repeat rw [Function.update_of_ne (by omega)]
    · intro i hi
      simp only [lowBit]
      repeat rw [Function.update_of_ne (by omega)]
    · rfl
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · simp [lowBit]
  · change s.registers 1 / 2 = _; exact hHalf
  · simpa [lowBit, hHalf] using hp.1
  · simpa [lowBit] using hp.2.1
  · simpa [lowBit] using hp.2.2

theorem highBit_invariant (q remaining : ℕ) (initial s : MachineState)
    (h : BitInv q initial (remaining + 1) s) (hHigh : ¬s.registers 0 < s.registers 1 / 2) :
    BitInv q initial remaining (highBit s remaining) := by
  have hHalf : s.registers 1 / 2 = (2 : ℝ) ^ remaining := by rw [h.width, pow_succ]; ring
  have hEq : (q : ℝ) = (s.indices 1 : ℝ) * 2 ^ (remaining + 1) + s.registers 0 := by
    simpa only [h.width] using h.reconstruction
  have hp := msb_high_step (q : ℝ) (s.registers 0) (s.indices 1) remaining hEq h.upper
    (by rw [← hHalf]; exact le_of_not_gt hHigh)
  have hc : Common initial (highBit s remaining) := by
    apply common_transfer initial s (highBit s remaining) h.toCommonData
    · intro i hi
      simp only [highBit]
      repeat rw [Function.update_of_ne (by omega)]
    · intro i hi
      simp only [highBit]
      repeat rw [Function.update_of_ne (by omega)]
    · rfl
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · simp [highBit]
  · change s.registers 1 / 2 = _; exact hHalf
  · simpa [highBit, hHalf] using hp.1
  · simpa [highBit, hHalf] using hp.2.1
  · simpa [highBit, hHalf] using hp.2.2

/-- Every bit is an actual guarded execution, including the final failed guard. -/
theorem bits_loop (q : ℕ) (initial : MachineState) (remaining : ℕ) (s : MachineState)
    (hpc : s.pc = 10) (h : BitInv q initial remaining s) :
    ∃ (t : ℕ) (final : MachineState), execute decoderProgram t s = some final ∧
      final.pc = 18 ∧ BitInv q initial 0 final ∧ t ≤ 8 * remaining + 1 := by
  induction remaining generalizing s with
  | zero =>
    refine ⟨1, {s with pc := 18}, ?_, rfl, ?_, by omega⟩
    · simp [execute, step, decoderProgram, hpc, h.zero, h.fuel]
    · change BitInv q initial 0 s; exact h
  | succ remaining ih =>
    by_cases hLow : s.registers 0 < s.registers 1 / 2
    · have he := lowBit_execute s remaining hpc h.fuel h.zero h.one h.two h.realTwo hLow
      obtain ⟨t, final, hf, hp, hi, ht⟩ := ih (lowBit s remaining) rfl
        (lowBit_invariant q remaining initial s h hLow)
      refine ⟨6 + t, final, ?_, hp, hi, by omega⟩
      rw [execute_add, he, Option.bind_some]
      exact hf
    · have he := highBit_execute s remaining hpc h.fuel h.zero h.one h.two h.realTwo hLow
      obtain ⟨t, final, hf, hp, hi, ht⟩ := ih (highBit s remaining) rfl
        (highBit_invariant q remaining initial s h hLow)
      refine ⟨8 + t, final, ?_, hp, hi, by omega⟩
      rw [execute_add, he, Option.bind_some]
      exact hf

theorem bit_zero_result (q : ℕ) (initial final : MachineState) (h : BitInv q initial 0 final) :
    final.indices 1 = q ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 := by
  have hEq : (q : ℝ) = (final.indices 1 : ℝ) + final.registers 0 := by
    simpa only [h.width, pow_zero, mul_one] using h.reconstruction
  have hUpper : final.registers 0 < 1 := by simpa only [pow_zero] using h.upper
  have hLowerIndex : final.indices 1 ≤ q := by
    exact_mod_cast (show (final.indices 1 : ℝ) ≤ (q : ℝ) by linarith [h.lower])
  have hUpperIndex : q < final.indices 1 + 1 := by
    exact_mod_cast (show (q : ℝ) < (final.indices 1 : ℝ) + 1 by linarith)
  have hOut : final.indices 1 = q := by omega
  refine ⟨hOut, ?_, ?_⟩
  · rw [hOut] at hEq; linarith
  · simpa only [pow_zero] using h.width

/-- Exact Nat extraction from an ordinary field word by one fixed program.
The encoded q is semantic input data, not an index/floor-conversion oracle. -/
theorem decoderProgram_correct (q : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hInput : initial.registers 0 = (q : ℝ)) :
    ∃ (t : ℕ) (final : MachineState), execute decoderProgram t initial = some final ∧
      Halted decoderProgram final ∧ final.pc = 18 ∧
      t ≤ 11 * Nat.clog 2 (q + 1) + 9 ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = initial.registers i) := by
  have hSetup := width_setup_execute initial hpc
  obtain ⟨wide, hw, hpw, hiw⟩ := width_loop q initial (Nat.clog 2 (q + 1)) 0 (widthReady initial)
    (by omega) rfl (widthReady_invariant q initial hInput)
  obtain ⟨tb, final, hb, hpf, hif, htb⟩ := bits_loop q initial (Nat.clog 2 (q + 1)) wide hpw
    (width_to_bits q initial wide hiw)
  have hResult := bit_zero_result q initial final hif
  refine ⟨7 + (3 * Nat.clog 2 (q + 1) + 1) + tb, final, ?_, ?_, hpf, by omega,
    hResult.1, hif.fuel, hResult.2.1, hResult.2.2, hif.memoryFrame, hif.metadata, hif.highRegisters⟩
  · rw [execute_add, execute_add, hSetup, Option.bind_some, hw, Option.bind_some]
    exact hb
  · simp [Halted, hpf, decoderProgram]

/-- Composable fixed decoder; its caller stop is fetched but unexecuted. -/
theorem decoderProgram_in_caller (before after : Program) (stop : Instruction)
    (q : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hInput : initial.registers 0 = (q : ℝ)) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before decoderProgram after stop) t initial = some final ∧
      (embedProgram before decoderProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 18 ∧ t ≤ 11 * Nat.clog 2 (q + 1) + 9 ∧
      final.indices 1 = q ∧ final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨t, result, he, hh, hp, ht, hq, hf, hr0, hr1, hm, hi, hr⟩ :=
    decoderProgram_correct q source rfl hInput
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length result, ?_, ?_, ?_, ht, hq, hf, hr0, hr1, hm, hi, hr⟩
  · have h := embedProgram_execute before decoderProgram after stop t source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before decoderProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

def wordPrefix : Program := [.read 0 5 1]

def wordDecoderProgram : Program := embedProgram wordPrefix decoderProgram [] .halt

theorem wordDecoderProgram_length : wordDecoderProgram.length = 20 := by decide

def loadedWord (s : MachineState) : MachineState :=
  {s with pc := 1, registers := Function.update s.registers 0 (s.memory (s.indices 5))}

theorem word_load_execute (s : MachineState) (hpc : s.pc = 0) :
    execute wordDecoderProgram 1 s = some (loadedWord s) := by
  simp [execute, step, wordDecoderProgram, wordPrefix, embedProgram, hpc, loadedWord]

/-- Ordinary memory-to-index extraction, with the load itself charged. -/
theorem wordDecoderProgram_correct (q : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hWord : initial.memory (initial.indices 5) = (q : ℝ)) :
    ∃ (t : ℕ) (final : MachineState), execute wordDecoderProgram t initial = some final ∧
      Halted wordDecoderProgram final ∧ final.pc = 19 ∧
      t ≤ 11 * Nat.clog 2 (q + 1) + 10 ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = initial.registers i) := by
  have hInput : (loadedWord initial).registers 0 = (q : ℝ) := by simpa [loadedWord] using hWord
  obtain ⟨t, final, he, hh, hp, ht, hq, hf, hr0, hr1, hm, hi, hr⟩ :=
    decoderProgram_in_caller wordPrefix [] .halt q (loadedWord initial) rfl hInput
  change execute wordDecoderProgram t (loadedWord initial) = some final at he
  change Halted wordDecoderProgram final at hh
  refine ⟨1 + t, final, ?_, hh, ?_, by omega, hq, hf, hr0, hr1, hm, hi, ?_⟩
  · rw [execute_add, word_load_execute initial hpc, Option.bind_some]
    exact he
  · simpa [wordPrefix] using hp
  · intro i hi4
    exact (hr i hi4).trans (by simp [loadedWord, Function.update_of_ne (by omega : i ≠ 0)])

theorem wordDecoderProgram_in_caller (before after : Program) (stop : Instruction)
    (q : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hWord : initial.memory (initial.indices 5) = (q : ℝ)) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before wordDecoderProgram after stop) t initial = some final ∧
      (embedProgram before wordDecoderProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 19 ∧ t ≤ 11 * Nat.clog 2 (q + 1) + 10 ∧
      final.indices 1 = q ∧ final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨t, result, he, hh, hp, ht, hq, hf, hr0, hr1, hm, hi, hr⟩ :=
    wordDecoderProgram_correct q source rfl hWord
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length result, ?_, ?_, ?_, ht, hq, hf, hr0, hr1, hm, hi, hr⟩
  · have h := embedProgram_execute before wordDecoderProgram after stop t source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before wordDecoderProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

end NLANaturalDecoder

end

/-! Actual fixed-width stack frame push/pop using the guarded decoder, with all word accesses and logarithmic metadata charges. -/

noncomputable section

namespace NLANaturalStackFrames

open DeterministicSpectralRegularisation NLANaturalDecoder
open scoped Classical

/-- Metadata registers are fixed by the algorithm's arity, independently of
its matrix/polynomial input dimension. -/
def frameSlots (F : ℕ) : List ℕ := (List.range F).map (fun i => 8 + i)

def pushCode : List ℕ → ℕ → Program
  | [], _ => []
  | slot :: rest, start =>
    [.indexToReal 0 slot (start + 1), .write 5 0 (start + 2), .indexAdd 5 5 6 (start + 3)] ++
      pushCode rest (start + 3)

def pushOne (s : MachineState) (slot : ℕ) : MachineState :=
  {s with
    pc := s.pc + 3
    registers := Function.update s.registers 0 (s.indices slot : ℝ)
    indices := Function.update s.indices 5 (s.indices 5 + 1)
    memory := Function.update s.memory (s.indices 5) (s.indices slot : ℝ)}

def pushRun : List ℕ → MachineState → MachineState
  | [], s => s
  | slot :: rest, s => pushRun rest (pushOne s slot)

theorem pushCode_length (slots : List ℕ) (start : ℕ) : (pushCode slots start).length = 3 * slots.length := by
  induction slots generalizing start with
  | nil => simp [pushCode]
  | cons slot rest ih => simp [pushCode, ih]; omega

theorem pushOne_execute (p : Program) (s : MachineState) (slot : ℕ)
    (hOne : s.indices 6 = 1)
    (h0 : p[s.pc]? = some (.indexToReal 0 slot (s.pc + 1)))
    (h1 : p[s.pc + 1]? = some (.write 5 0 (s.pc + 2)))
    (h2 : p[s.pc + 2]? = some (.indexAdd 5 5 6 (s.pc + 3))) :
    execute p 3 s = some (pushOne s slot) := by
  simp [execute, step, h0, h1, h2, hOne, pushOne, Nat.add_assoc]

/-- Every fixed-field push is an actual three-instruction block. -/
theorem pushCode_execute (slots : List ℕ) (before after : Program) (s : MachineState)
    (hpc : s.pc = before.length) (hOne : s.indices 6 = 1) :
    execute (before ++ pushCode slots before.length ++ after) (3 * slots.length) s =
      some (pushRun slots s) := by
  induction slots generalizing before s with
  | nil => simp [pushCode, pushRun, execute]
  | cons slot rest ih =>
    let headCode : Program := [.indexToReal 0 slot (before.length + 1),
      .write 5 0 (before.length + 2), .indexAdd 5 5 6 (before.length + 3)]
    let p := before ++ pushCode (slot :: rest) before.length ++ after
    have h0 : p[s.pc]? = some (.indexToReal 0 slot (s.pc + 1)) := by
      rw [hpc]
      simpa [p, pushCode, List.append_assoc] using instruction_at_prefix before
        ([.write 5 0 (before.length + 2), .indexAdd 5 5 6 (before.length + 3)] ++
          pushCode rest (before.length + 3) ++ after) (.indexToReal 0 slot (before.length + 1))
    have h1 : p[s.pc + 1]? = some (.write 5 0 (s.pc + 2)) := by
      rw [hpc]
      simpa [p, pushCode, List.append_assoc] using instruction_at_prefix
        (before ++ [.indexToReal 0 slot (before.length + 1)])
        ([.indexAdd 5 5 6 (before.length + 3)] ++ pushCode rest (before.length + 3) ++ after)
        (.write 5 0 (before.length + 2))
    have h2 : p[s.pc + 2]? = some (.indexAdd 5 5 6 (s.pc + 3)) := by
      rw [hpc]
      simpa [p, pushCode, List.append_assoc] using instruction_at_prefix
        (before ++ [.indexToReal 0 slot (before.length + 1), .write 5 0 (before.length + 2)])
        (pushCode rest (before.length + 3) ++ after) (.indexAdd 5 5 6 (before.length + 3))
    have he := pushOne_execute p s slot hOne h0 h1 h2
    let tailBefore := before ++ headCode
    have hp : (pushOne s slot).pc = tailBefore.length := by simp [pushOne, tailBefore, headCode, hpc]
    have ho : (pushOne s slot).indices 6 = 1 := by simpa [pushOne] using hOne
    have ht := ih tailBefore (pushOne s slot) hp ho
    have hProgram : p = tailBefore ++ pushCode rest tailBefore.length ++ after := by
      simp [p, tailBefore, headCode, pushCode, List.append_assoc]
    change execute p (3 * (slot :: rest).length) s = _
    rw [show 3 * (slot :: rest).length = 3 + 3 * rest.length by simp; omega,
      execute_add, he, Option.bind_some, hProgram]
    exact ht

theorem pushRun_pc (slots : List ℕ) (s : MachineState) :
    (pushRun slots s).pc = s.pc + 3 * slots.length := by
  induction slots generalizing s with
  | nil => simp [pushRun]
  | cons slot rest ih => simp [pushRun, ih, pushOne]; omega

theorem pushRun_pointer (slots : List ℕ) (s : MachineState) :
    (pushRun slots s).indices 5 = s.indices 5 + slots.length := by
  induction slots generalizing s with
  | nil => simp [pushRun]
  | cons slot rest ih => simp [pushRun, ih, pushOne]; omega

theorem pushRun_index_frame (slots : List ℕ) (s : MachineState) (i : ℕ) (hi : i ≠ 5) :
    (pushRun slots s).indices i = s.indices i := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih => simpa [pushRun, pushOne, hi] using ih (pushOne s slot)

theorem pushRun_real_frame (slots : List ℕ) (s : MachineState) (i : ℕ) (hi : i ≠ 0) :
    (pushRun slots s).registers i = s.registers i := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih => simpa [pushRun, pushOne, hi] using ih (pushOne s slot)

/-- Consecutive ordinary real-word storage of exact natural metadata. -/
def frameMemory : (ℕ → ℝ) → ℕ → List ℕ → (ℕ → ℝ)
  | memory, _, [] => memory
  | memory, base, q :: rest => frameMemory (Function.update memory base (q : ℝ)) (base + 1) rest

theorem map_update_of_avoids (slots : List ℕ) (indices : ℕ → ℕ) (d v : ℕ) :
    (∀ r ∈ slots, r ≠ d) → slots.map (Function.update indices d v) = slots.map indices := by
  induction slots with
  | nil => intro h; rfl
  | cons r rest ih =>
    intro h
    have hr : r ≠ d := h r (by simp)
    have ht : ∀ a ∈ rest, a ≠ d := fun a ha => h a (by simp [ha])
    simp only [List.map_cons, Function.update_of_ne hr]
    rw [ih ht]

theorem frameMemory_outside (memory : ℕ → ℝ) (base : ℕ) (values : List ℕ) (a : ℕ)
    (h : a < base ∨ base + values.length ≤ a) : frameMemory memory base values a = memory a := by
  induction values generalizing memory base with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.length_cons] at h
    have hn : a ≠ base := by omega
    have ht : a < base + 1 ∨ base + 1 + rest.length ≤ a := by omega
    change frameMemory (Function.update memory base (q : ℝ)) (base + 1) rest a = memory a
    rw [ih _ _ ht, Function.update_of_ne hn]

theorem frameMemory_value (memory : ℕ → ℝ) (base : ℕ) (values : List ℕ) (i : ℕ)
    (hi : i < values.length) : frameMemory memory base values (base + i) = (values.getD i 0 : ℝ) := by
  induction values generalizing memory base i with
  | nil => simp at hi
  | cons q rest ih =>
    cases i with
    | zero =>
      change frameMemory (Function.update memory base (q : ℝ)) (base + 1) rest base = (q : ℝ)
      rw [frameMemory_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
    | succ i =>
      change frameMemory (Function.update memory base (q : ℝ)) (base + 1) rest (base + (i + 1)) =
        (rest.getD i 0 : ℝ)
      rw [show base + (i + 1) = (base + 1) + i by omega]
      exact ih _ _ i (by simpa using hi)

theorem pushRun_memory (slots : List ℕ) (s : MachineState) :
    (∀ r ∈ slots, r ≠ 5) → (pushRun slots s).memory =
      frameMemory s.memory (s.indices 5) (slots.map s.indices) := by
  induction slots generalizing s with
  | nil => intro h; rfl
  | cons slot rest ih =>
    intro h
    have ht : ∀ r ∈ rest, r ≠ 5 := fun r hr => h r (by simp [hr])
    have hMap : rest.map (pushOne s slot).indices = rest.map s.indices :=
      map_update_of_avoids rest s.indices 5 (s.indices 5 + 1) ht
    rw [pushRun, ih (pushOne s slot) ht, hMap]
    rfl

theorem frameSlots_length (F : ℕ) : (frameSlots F).length = F := by simp [frameSlots]

theorem frameSlots_avoids (F d : ℕ) (hd : d < 8) : ∀ r ∈ frameSlots F, r ≠ d := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  omega

theorem frameSlots_word (F i : ℕ) (hi : i < F) (indices : ℕ → ℕ) :
    ((frameSlots F).map indices).getD i 0 = indices (8 + i) := by
  simp [frameSlots, List.getD, hi]

def pushInitial (s : MachineState) : MachineState :=
  {s with pc := 1, indices := Function.update s.indices 6 1}

def pushProgram (F : ℕ) : Program :=
  [.indexLiteral 6 1 1] ++ pushCode (frameSlots F) 1 ++ [.halt]

theorem pushProgram_length (F : ℕ) : (pushProgram F).length = 3 * F + 2 := by
  simp [pushProgram, pushCode_length, frameSlots_length]

/-- Fixed arity means fixed code independently of the input dimension. All
metadata words are materialized by actual indexToReal and memory stores. -/
theorem pushProgram_correct (F base : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hBase : initial.indices 5 = base) :
    ∃ final : MachineState, execute (pushProgram F) (3 * F + 1) initial = some final ∧
      Halted (pushProgram F) final ∧ final.pc = 3 * F + 1 ∧ final.indices 5 = base + F ∧
      (∀ i < F, final.memory (base + i) = (initial.indices (8 + i) : ℝ)) ∧
      (∀ a, a < base ∨ base + F ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, i ≠ 5 → i ≠ 6 → final.indices i = initial.indices i) ∧
      (∀ i, i ≠ 0 → final.registers i = initial.registers i) := by
  let final := pushRun (frameSlots F) (pushInitial initial)
  have hSetup : execute (pushProgram F) 1 initial = some (pushInitial initial) := by
    simp [execute, step, pushProgram, hpc, pushInitial]
  have hTail : execute (pushProgram F) (3 * F) (pushInitial initial) = some final := by
    simpa [pushProgram, frameSlots_length, final] using
      pushCode_execute (frameSlots F) [.indexLiteral 6 1 1] [.halt] (pushInitial initial) rfl
        (by simp [pushInitial])
  have hp : final.pc = 3 * F + 1 := by
    simp [final, pushRun_pc, pushInitial, frameSlots_length]
    omega
  have hMap : (frameSlots F).map (pushInitial initial).indices = (frameSlots F).map initial.indices :=
    map_update_of_avoids (frameSlots F) initial.indices 6 1 (frameSlots_avoids F 6 (by omega))
  have hm : final.memory = frameMemory initial.memory base ((frameSlots F).map initial.indices) := by
    change (pushRun (frameSlots F) (pushInitial initial)).memory = _
    rw [pushRun_memory _ _ (frameSlots_avoids F 5 (by omega)), hMap]
    simp only [pushInitial, Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), hBase]
  refine ⟨final, ?_, ?_, hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 3 * F + 1 = 1 + 3 * F by omega, execute_add, hSetup, Option.bind_some]
    exact hTail
  · let before : Program := [.indexLiteral 6 1 1] ++ pushCode (frameSlots F) 1
    have hLen : before.length = 3 * F + 1 := by
      simp [before, pushCode_length, frameSlots_length]
    change (before ++ [.halt])[final.pc]? = some .halt
    rw [hp, ← hLen]
    exact instruction_at_prefix before [] .halt
  · simp [final, pushRun_pointer, pushInitial, hBase, frameSlots_length]
  · intro i hi
    rw [hm, frameMemory_value _ _ _ i (by simpa [frameSlots_length] using hi),
      frameSlots_word F i hi]
  · intro a ha
    rw [hm]
    exact frameMemory_outside _ _ _ _ (by simpa [frameSlots_length] using ha)
  · intro i hi5 hi6
    change (pushRun (frameSlots F) (pushInitial initial)).indices i = _
    rw [pushRun_index_frame _ _ i hi5]
    simp [pushInitial, hi6]
  · intro i hi
    change (pushRun (frameSlots F) (pushInitial initial)).registers i = _
    rw [pushRun_real_frame _ _ i hi]
    rfl

/-- Each fixed metadata slot gets one actual ordinary-memory decoder block,
followed by a Nat-index copy and pointer advance. -/
def popCode : List ℕ → ℕ → Program
  | [], _ => []
  | slot :: rest, start =>
    wordDecoderProgram.map (relocateInstruction start (.indexAdd slot 1 0 (start + 20))) ++
      [.indexAdd 5 5 6 (start + 21)] ++ popCode rest (start + 21)

def restoreSlots : List ℕ → List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], _, indices => indices
  | slot :: rest, values, indices =>
    restoreSlots rest values.tail (Function.update indices slot (values.headD 0))

def popFinish (s : MachineState) (slot q : ℕ) : MachineState :=
  {s with
    pc := s.pc + 2
    indices := Function.update (Function.update s.indices slot q) 5 (s.indices 5 + 1)}

theorem popCode_length (slots : List ℕ) (start : ℕ) : (popCode slots start).length = 21 * slots.length := by
  induction slots generalizing start with
  | nil => simp [popCode]
  | cons slot rest ih => simp [popCode, wordDecoderProgram_length, ih] <;> omega

theorem popFinish_execute (p : Program) (s : MachineState) (slot q : ℕ) (hSlot : 8 ≤ slot)
    (hQ : s.indices 1 = q) (hZero : s.indices 0 = 0) (hOne : s.indices 6 = 1)
    (h0 : p[s.pc]? = some (.indexAdd slot 1 0 (s.pc + 1)))
    (h1 : p[s.pc + 1]? = some (.indexAdd 5 5 6 (s.pc + 2))) :
    execute p 2 s = some (popFinish s slot q) := by
  have h5 : (5 : ℕ) ≠ slot := by omega
  have h6 : (6 : ℕ) ≠ slot := by omega
  simp [execute, step, h0, h1, hQ, hZero, hOne, popFinish, Function.update_of_ne h5,
    Function.update_of_ne h6]

def popPrefix (F : ℕ) : Program := [
  .indexLiteral 6 1 1,
  .indexLiteral 7 F 2,
  .indexSub 5 5 7 3]

def popProgram (F : ℕ) : Program := popPrefix F ++ popCode (frameSlots F) 3 ++
  [.indexSub 5 5 7 (21 * F + 4), .halt]

theorem popProgram_length (F : ℕ) : (popProgram F).length = 21 * F + 5 := by
  simp [popProgram, popPrefix, popCode_length, frameSlots_length] <;> omega

def decodeWork : List ℕ → ℕ
  | [] => 0
  | q :: rest => Nat.clog 2 (q + 1) + decodeWork rest

theorem restoreSlots_congr (slots values : List ℕ) (left right : ℕ → ℕ)
    (h : ∀ i, 6 ≤ i → left i = right i) :
    ∀ i, 6 ≤ i → restoreSlots slots values left i = restoreSlots slots values right i := by
  induction slots generalizing values left right with
  | nil => exact h
  | cons slot rest ih =>
    apply ih values.tail
    intro i hi
    by_cases hs : i = slot
    · subst i; simp
    · simp only [Function.update_of_ne hs]
      exact h i hi

/-- One materialized stack-word read, actual logarithmic decode, Nat metadata
copy and pointer advance in an arbitrary caller. -/
theorem pop_field_execute (slot : ℕ) (rest : List ℕ) (before after : Program)
    (q : ℕ) (s : MachineState) (hSlot : 8 ≤ slot) (hpc : s.pc = before.length)
    (hOne : s.indices 6 = 1) (hWord : s.memory (s.indices 5) = (q : ℝ)) :
    ∃ (t : ℕ) (final : MachineState),
      execute (before ++ popCode (slot :: rest) before.length ++ after) t s = some final ∧
      t ≤ 11 * Nat.clog 2 (q + 1) + 12 ∧ final.pc = before.length + 21 ∧
      final.indices 5 = s.indices 5 + 1 ∧ final.indices slot = q ∧ final.memory = s.memory ∧
      (∀ i, 6 ≤ i → final.indices i = Function.update s.indices slot q i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  let stop : Instruction := .indexAdd slot 1 0 (before.length + 20)
  let tail : Program := [.indexAdd 5 5 6 (before.length + 21)] ++
    popCode rest (before.length + 21) ++ after
  let p := before ++ popCode (slot :: rest) before.length ++ after
  have hProgram : p = embedProgram before wordDecoderProgram tail stop := by
    simp [p, popCode, tail, stop, embedProgram, List.append_assoc]
  obtain ⟨t, decoded, he, hAt, hp, ht, hQ, hFuel, hR0, hR1, hm, hi, hr⟩ :=
    wordDecoderProgram_in_caller before tail stop q s hpc hWord
  rw [← hProgram] at he hAt
  have hCopy : p[decoded.pc]? = some (.indexAdd slot 1 0 (decoded.pc + 1)) := by
    simpa [stop, hp, Nat.add_assoc] using hAt
  have hAdvance : p[decoded.pc + 1]? = some (.indexAdd 5 5 6 (decoded.pc + 2)) := by
    rw [hp]
    have h := instruction_at_prefix
      (before ++ wordDecoderProgram.map (relocateInstruction before.length stop))
      (popCode rest (before.length + 21) ++ after) (.indexAdd 5 5 6 (before.length + 21))
    simpa [p, popCode, wordDecoderProgram_length, List.append_assoc, Nat.add_assoc] using h
  have hOneDecoded : decoded.indices 6 = 1 := (hi 6 (by omega)).trans hOne
  have hFinish := popFinish_execute p decoded slot q hSlot hQ hFuel hOneDecoded hCopy hAdvance
  refine ⟨t + 2, popFinish decoded slot q, ?_, by omega, ?_, ?_, ?_, hm, ?_, hr⟩
  · rw [execute_add, he, Option.bind_some]
    exact hFinish
  · simp [popFinish, hp, Nat.add_assoc]
  · change decoded.indices 5 + 1 = _
    rw [hi 5 (by omega)]
  · simp [popFinish, Function.update_of_ne (by omega : slot ≠ 5)]
  · intro i hi6
    change Function.update (Function.update decoded.indices slot q) 5 (decoded.indices 5 + 1) i = _
    rw [Function.update_of_ne (by omega : i ≠ 5)]
    by_cases hs : i = slot
    · subst i; simp
    · rw [Function.update_of_ne hs, Function.update_of_ne hs, hi i (by omega)]

theorem popCode_execute (slots values : List ℕ) (before after : Program) (s : MachineState)
    (hLength : values.length = slots.length) (hSlots : ∀ slot ∈ slots, 8 ≤ slot)
    (hpc : s.pc = before.length) (hOne : s.indices 6 = 1)
    (hWords : ∀ i < values.length, s.memory (s.indices 5 + i) = (values.getD i 0 : ℝ)) :
    ∃ (t : ℕ) (final : MachineState),
      execute (before ++ popCode slots before.length ++ after) t s = some final ∧
      t ≤ 11 * decodeWork values + 12 * slots.length ∧
      final.pc = before.length + 21 * slots.length ∧
      final.indices 5 = s.indices 5 + slots.length ∧ final.memory = s.memory ∧
      (∀ i, 6 ≤ i → final.indices i = restoreSlots slots values s.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = s.registers i) := by
  induction slots generalizing values before s with
  | nil =>
    have hv : values = [] := List.length_eq_zero_iff.mp (by simpa using hLength)
    subst values
    exact ⟨0, s, by simp [popCode, execute], by simp [decodeWork], by simpa using hpc,
      by simp, rfl, by intro i hi; rfl, by intro i hi; rfl⟩
  | cons slot rest ih =>
    cases values with
    | nil => simp at hLength
    | cons q qs =>
      have hs : 8 ≤ slot := hSlots slot (by simp)
      have hRest : ∀ a ∈ rest, 8 ≤ a := fun a ha => hSlots a (by simp [ha])
      have hWord : s.memory (s.indices 5) = (q : ℝ) := by
        simpa using hWords 0 (by simp)
      obtain ⟨t, next, he, ht, hp, hPointer, hQ, hm, hi, hr⟩ :=
        pop_field_execute slot rest before after q s hs hpc hOne hWord
      let stop : Instruction := .indexAdd slot 1 0 (before.length + 20)
      let tailBefore := before ++ wordDecoderProgram.map (relocateInstruction before.length stop) ++
        [.indexAdd 5 5 6 (before.length + 21)]
      have hLen : tailBefore.length = before.length + 21 := by
        simp [tailBefore, wordDecoderProgram_length] <;> omega
      have hProgram : before ++ popCode (slot :: rest) before.length ++ after =
          tailBefore ++ popCode rest tailBefore.length ++ after := by
        simp [popCode, tailBefore, stop, wordDecoderProgram_length, List.append_assoc]
      have hNextPC : next.pc = tailBefore.length := hp.trans hLen.symm
      have hNextOne : next.indices 6 = 1 := by
        rw [hi 6 (by omega), Function.update_of_ne (by omega : (6 : ℕ) ≠ slot), hOne]
      have hNextWords : ∀ i < qs.length,
          next.memory (next.indices 5 + i) = (qs.getD i 0 : ℝ) := by
        intro i hI
        rw [hm, hPointer, show s.indices 5 + 1 + i = s.indices 5 + (i + 1) by omega]
        exact hWords (i + 1) (by simpa using hI)
      obtain ⟨u, final, heu, hu, hpu, hptru, hmu, hiu, hru⟩ :=
        ih qs tailBefore next (by simpa using hLength) hRest hNextPC hNextOne hNextWords
      refine ⟨t + u, final, ?_, ?_, ?_, ?_, hmu.trans hm, ?_, ?_⟩
      · rw [execute_add, he, Option.bind_some, hProgram]
        exact heu
      · simp only [decodeWork, List.length_cons] at *
        omega
      · rw [hpu, hLen]
        simp only [List.length_cons]
        omega
      · rw [hptru, hPointer]
        simp only [List.length_cons]
        omega
      · intro i hI
        rw [hiu i hI]
        exact restoreSlots_congr rest qs next.indices (Function.update s.indices slot q) hi i hI
      · intro i hI
        exact (hru i hI).trans (hr i hI)

theorem restoreSlots_outside (slots values : List ℕ) (indices : ℕ → ℕ) (i : ℕ)
    (hi : i ∉ slots) : restoreSlots slots values indices i = indices i := by
  induction slots generalizing values indices with
  | nil => rfl
  | cons slot rest ih =>
    have hNe : i ≠ slot := by intro h; subst i; exact hi (by simp)
    change restoreSlots rest values.tail (Function.update indices slot (values.headD 0)) i = _
    rw [ih _ _ (by intro h; exact hi (by simp [h])), Function.update_of_ne hNe]

theorem restoreSlots_value (slots values : List ℕ) (indices : ℕ → ℕ)
    (hLength : values.length = slots.length) (hDistinct : slots.Nodup)
    (j : ℕ) (hj : j < slots.length) :
    restoreSlots slots values indices (slots.getD j 0) = values.getD j 0 := by
  induction slots generalizing values indices j with
  | nil => simp at hj
  | cons slot rest ih =>
    cases values with
    | nil => simp at hLength
    | cons q qs =>
      cases j with
      | zero =>
        change restoreSlots rest qs (Function.update indices slot q) slot = q
        rw [restoreSlots_outside rest qs _ slot (List.nodup_cons.mp hDistinct).1]
        simp
      | succ j =>
        change restoreSlots rest qs (Function.update indices slot q) (rest.getD j 0) = qs.getD j 0
        exact ih qs _ (by simpa using hLength) (List.nodup_cons.mp hDistinct).2 j (by simpa using hj)

theorem frameSlots_distinct (F : ℕ) : (frameSlots F).Nodup := by
  exact List.Nodup.map (by intro a b h; change 8 + a = 8 + b at h; omega) List.nodup_range

theorem frameSlots_at (F i : ℕ) (hi : i < F) : (frameSlots F).getD i 0 = 8 + i := by
  simp [frameSlots, List.getD, hi]

theorem frameSlots_high (F : ℕ) : ∀ slot ∈ frameSlots F, 8 ≤ slot := by
  intro slot hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  omega

def popInitial (F : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update (Function.update (Function.update s.indices 6 1) 7 F) 5 (s.indices 5 - F)}

def popRewind (s : MachineState) : MachineState :=
  {s with pc := s.pc + 1, indices := Function.update s.indices 5 (s.indices 5 - s.indices 7)}

/-- A complete materialized fixed-arity pop. The variable clock is the sum of
the actual word-decoder clocks; the final pointer is the start of the frame. -/
theorem popProgram_correct (F base : ℕ) (values : List ℕ) (initial : MachineState)
    (hLength : values.length = F) (hpc : initial.pc = 0)
    (hTop : initial.indices 5 = base + F)
    (hWords : ∀ i < F, initial.memory (base + i) = (values.getD i 0 : ℝ)) :
    ∃ (t : ℕ) (final : MachineState), execute (popProgram F) t initial = some final ∧
      Halted (popProgram F) final ∧ t ≤ 11 * decodeWork values + 12 * F + 4 ∧
      final.pc = 21 * F + 4 ∧ final.indices 5 = base ∧ final.memory = initial.memory ∧
      (∀ i < F, final.indices (8 + i) = values.getD i 0) ∧
      (∀ i, 8 + F ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = initial.registers i) := by
  have hSetup : execute (popProgram F) 3 initial = some (popInitial F initial) := by
    simp [execute, step, popProgram, popPrefix, hpc, popInitial]
  have hPointer : (popInitial F initial).indices 5 = base := by
    simp [popInitial, hTop]
  obtain ⟨t, body, he, ht, hp, hPtr, hm, hi, hr⟩ := popCode_execute (frameSlots F) values
    (popPrefix F) [.indexSub 5 5 7 (21 * F + 4), .halt] (popInitial F initial)
    (by simpa [frameSlots_length] using hLength) (frameSlots_high F)
    (by simp [popInitial, popPrefix]) (by simp [popInitial])
    (by intro i hI; simpa [popInitial, hTop] using hWords i (by simpa [hLength] using hI))
  have hBodyPC : body.pc = 21 * F + 3 := by simpa [popPrefix, frameSlots_length, Nat.add_comm] using hp
  have hBodyPtr : body.indices 5 = base + F := by simpa [hPointer, frameSlots_length] using hPtr
  have hSeven : body.indices 7 = F := by
    rw [hi 7 (by omega), restoreSlots_outside _ _ _ 7]
    · simp [popInitial]
    · exact fun h => (frameSlots_avoids F 7 (by omega) 7 h) rfl
  have hFetch : (popProgram F)[body.pc]? = some (.indexSub 5 5 7 (body.pc + 1)) := by
    let before := popPrefix F ++ popCode (frameSlots F) 3
    have hLen : before.length = 21 * F + 3 := by
      simp [before, popPrefix, popCode_length, frameSlots_length] <;> omega
    change (before ++ [.indexSub 5 5 7 (21 * F + 4), .halt])[body.pc]? = _
    rw [hBodyPC, ← hLen]
    simpa [hLen] using instruction_at_prefix before [.halt] (.indexSub 5 5 7 (21 * F + 4))
  have hLast : execute (popProgram F) 1 body = some (popRewind body) := by
    simp [execute, step, hFetch, popRewind]
  have hFinalPC : (popRewind body).pc = 21 * F + 4 := by simp [popRewind, hBodyPC] <;> omega
  have ht' : t ≤ 11 * decodeWork values + 12 * F := by simpa [frameSlots_length] using ht
  refine ⟨3 + t + 1, popRewind body, ?_, ?_, by omega,
    hFinalPC, ?_, by simpa [popRewind, popInitial] using hm, ?_, ?_,
    by simpa [popRewind, popInitial] using hr⟩
  · rw [execute_add, execute_add, hSetup, Option.bind_some]
    change (execute (popProgram F) t (popInitial F initial)).bind _ = _
    have he' : execute (popProgram F) t (popInitial F initial) = some body := by
      simpa [popProgram, popPrefix] using he
    rw [he', Option.bind_some]
    exact hLast
  · let before := popPrefix F ++ popCode (frameSlots F) 3 ++ [.indexSub 5 5 7 (21 * F + 4)]
    have hLen : before.length = 21 * F + 4 := by
      simp [before, popPrefix, popCode_length, frameSlots_length] <;> omega
    change (popProgram F)[(popRewind body).pc]? = some .halt
    rw [show popProgram F = before ++ [.halt] by simp [popProgram, before, List.append_assoc]]
    rw [hFinalPC, ← hLen]
    exact instruction_at_prefix before [] .halt
  · simp [popRewind, hBodyPtr, hSeven]
  · intro i hI
    change Function.update body.indices 5 (body.indices 5 - body.indices 7) (8 + i) = _
    rw [Function.update_of_ne (by omega : 8 + i ≠ 5), hi (8 + i) (by omega)]
    rw [← frameSlots_at F i hI]
    exact restoreSlots_value (frameSlots F) values (popInitial F initial).indices
      (by simpa [frameSlots_length] using hLength) (frameSlots_distinct F) i (by simpa [frameSlots_length] using hI)
  · intro i hI
    have hOut : i ∉ frameSlots F := by
      intro hs
      obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hs
      have hJ : j < F := List.mem_range.mp hj
      omega
    change Function.update body.indices 5 (body.indices 5 - body.indices 7) i = _
    rw [Function.update_of_ne (by omega : i ≠ 5), hi i (by omega),
      restoreSlots_outside _ _ _ i hOut]
    simp [popInitial, Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 6), Function.update_of_ne (by omega : i ≠ 7)]

theorem pushProgram_in_caller (before after : Program) (stop : Instruction)
    (F base : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hBase : initial.indices 5 = base) :
    ∃ final : MachineState,
      execute (embedProgram before (pushProgram F) after stop) (3 * F + 1) initial = some final ∧
      (embedProgram before (pushProgram F) after stop)[final.pc]? = some stop ∧
      final.pc = before.length + (3 * F + 1) ∧ final.indices 5 = base + F ∧
      (∀ i < F, final.memory (base + i) = (initial.indices (8 + i) : ℝ)) ∧
      (∀ a, a < base ∨ base + F ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, i ≠ 5 → i ≠ 6 → final.indices i = initial.indices i) ∧
      (∀ i, i ≠ 0 → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨result, he, hh, hp, hPtr, hm, hmo, hi, hr⟩ := pushProgram_correct F base source rfl hBase
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨relocateState before.length result, ?_, ?_, ?_, hPtr, hm, hmo, hi, hr⟩
  · have h := embedProgram_execute before (pushProgram F) after stop (3 * F + 1) source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before (pushProgram F) after stop result hh
  · change before.length + result.pc = _
    rw [hp]

theorem popProgram_in_caller (before after : Program) (stop : Instruction)
    (F base : ℕ) (values : List ℕ) (initial : MachineState)
    (hLength : values.length = F) (hpc : initial.pc = before.length)
    (hTop : initial.indices 5 = base + F)
    (hWords : ∀ i < F, initial.memory (base + i) = (values.getD i 0 : ℝ)) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before (popProgram F) after stop) t initial = some final ∧
      (embedProgram before (popProgram F) after stop)[final.pc]? = some stop ∧
      final.pc = before.length + (21 * F + 4) ∧ t ≤ 11 * decodeWork values + 12 * F + 4 ∧
      final.indices 5 = base ∧ final.memory = initial.memory ∧
      (∀ i < F, final.indices (8 + i) = values.getD i 0) ∧
      (∀ i, 8 + F ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨t, result, he, hh, ht, hp, hPtr, hm, hi, hio, hr⟩ :=
    popProgram_correct F base values source hLength rfl hTop hWords
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length result, ?_, ?_, ?_, ht, hPtr, hm, hi, hio, hr⟩
  · have h := embedProgram_execute before (popProgram F) after stop t source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before (popProgram F) after stop result hh
  · change before.length + result.pc = _
    rw [hp]

theorem decodeWork_bound (values : List ℕ) (B : ℕ)
    (hBound : ∀ q ∈ values, q ≤ B) :
    decodeWork values ≤ values.length * Nat.clog 2 (B + 1) := by
  induction values with
  | nil => simp [decodeWork]
  | cons q rest ih =>
    have hQ := Nat.clog_mono_right 2 (Nat.add_le_add_right (hBound q (by simp)) 1)
    have hRest := ih (by intro a ha; exact hBound a (by simp [ha]))
    simp only [decodeWork, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- B is a proof-side bound only: it is never loaded, tested or supplied to
the pop program. Relative offsets bounded by polynomial workspace therefore
have logarithmic decoding cost in the input dimension. -/
theorem popProgram_bounded (F base B : ℕ) (values : List ℕ) (initial : MachineState)
    (hLength : values.length = F) (hBound : ∀ q ∈ values, q ≤ B)
    (hpc : initial.pc = 0) (hTop : initial.indices 5 = base + F)
    (hWords : ∀ i < F, initial.memory (base + i) = (values.getD i 0 : ℝ)) :
    ∃ (t : ℕ) (final : MachineState), execute (popProgram F) t initial = some final ∧
      Halted (popProgram F) final ∧ t ≤ 11 * F * Nat.clog 2 (B + 1) + 12 * F + 4 ∧
      final.indices 5 = base ∧ final.memory = initial.memory ∧
      (∀ i < F, final.indices (8 + i) = values.getD i 0) ∧
      (∀ i, 8 + F ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨t, final, he, hh, ht, hp, hPtr, hm, hi, hio, hr⟩ :=
    popProgram_correct F base values initial hLength hpc hTop hWords
  have hWork := decodeWork_bound values B hBound
  rw [hLength] at hWork
  refine ⟨t, final, he, hh, ?_, hPtr, hm, hi, hio, hr⟩
  calc
    t ≤ 11 * decodeWork values + 12 * F + 4 := ht
    _ ≤ 11 * (F * Nat.clog 2 (B + 1)) + 12 * F + 4 := by omega
    _ = _ := by ring

/-- The memory produced by an actual push satisfies the actual pop's input
contract, even if the caller subsequently changes all saved metadata slots. -/
theorem pop_restores_pushed_metadata (F base : ℕ) (saved callee : MachineState)
    (hpc : callee.pc = 0) (hTop : callee.indices 5 = base + F)
    (hMemory : ∀ i < F, callee.memory (base + i) = (saved.indices (8 + i) : ℝ)) :
    ∃ (t : ℕ) (final : MachineState), execute (popProgram F) t callee = some final ∧
      Halted (popProgram F) final ∧
      t ≤ 11 * decodeWork ((frameSlots F).map saved.indices) + 12 * F + 4 ∧
      final.indices 5 = base ∧ final.memory = callee.memory ∧
      (∀ i < F, final.indices (8 + i) = saved.indices (8 + i)) ∧
      (∀ i, 8 + F ≤ i → final.indices i = callee.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = callee.registers i) := by
  obtain ⟨t, final, he, hh, ht, hp, hPtr, hm, hi, hio, hr⟩ := popProgram_correct F base
    ((frameSlots F).map saved.indices) callee (by simp [frameSlots_length]) hpc hTop
    (by intro i hI; rw [frameSlots_word F i hI]; exact hMemory i hI)
  refine ⟨t, final, he, hh, ht, hPtr, hm, ?_, hio, hr⟩
  intro i hI
  have h := hi i hI
  rw [frameSlots_word F i hI] at h
  exact h

end NLANaturalStackFrames

end

/-! Actual fixed22/24-entry scalar integer power from ordinary words with logarithmic charged cost and complete caller frames. -/

noncomputable section

namespace NLAScalarIntegerPower

open DeterministicSpectralRegularisation NLANaturalDecoder
open scoped Classical

/- The width and binary reconstruction invariants reuse NaturalDecoderWork
   (d4dfc6e91a54934b4df296cf9900fea703c57721394add3857aed1ee9fcf8d8d).
   Register5 is the scalar input; register4 is its accumulated power. -/
def powerProgram : Program := [
  .literal 1 1 1, .literal 2 2 2,
  .indexLiteral 0 0 3, .indexLiteral 1 0 4, .indexLiteral 2 0 5,
  .indexLiteral 3 1 6, .indexLiteral 4 2 7,
  .branchLT 0 1 10 8, .add 1 1 1 9, .indexAdd 0 0 3 7,
  .literal 4 1 11,
  .indexBranchLT 2 0 12 21,
  .div 3 1 2 13, .mul 4 4 4 14, .indexMul 1 1 4 15,
  .branchLT 0 3 19 16, .sub 0 0 3 17,
  .indexAdd 1 1 3 18, .mul 4 4 5 19,
  .copy 1 3 20, .indexSub 0 0 3 11, .halt]

theorem powerProgram_length : powerProgram.length = 22 := by decide

def setAccumulator (s : MachineState) (v : ℝ) : MachineState :=
  {s with registers := Function.update s.registers 4 v}

theorem setAccumulator_idem (s : MachineState) (u v : ℝ) :
    setAccumulator (setAccumulator s u) v = setAccumulator s v := by
  cases s
  simp [setAccumulator, Function.update_idem]

theorem bitInv_setAccumulator (q remaining : ℕ) (initial s : MachineState) (v : ℝ)
    (h : BitInv q initial remaining s) :
    BitInv q (setAccumulator initial v) remaining (setAccumulator s v) := by
  refine ⟨?_, h.fuel, h.width, h.reconstruction, h.lower, h.upper⟩
  refine ⟨h.zero, h.one, h.two, h.realTwo, h.metadata, ?_, h.memoryFrame⟩
  intro i hi
  by_cases he : i = 4
  · simp [setAccumulator, he]
  · simpa [setAccumulator, Function.update_of_ne he] using h.highRegisters i hi

def powerReady (s : MachineState) : MachineState :=
  {setAccumulator s 1 with pc := 11}

def lowPower (s : MachineState) (remaining : ℕ) : MachineState :=
  {setAccumulator (lowBit s remaining) (s.registers 4 * s.registers 4) with pc := 11}

def highPower (s : MachineState) (remaining : ℕ) : MachineState :=
  {setAccumulator (highBit s remaining)
    (s.registers 4 * s.registers 4 * s.registers 5) with pc := 11}

def PowerInv (q : ℕ) (initial : MachineState) (remaining : ℕ) (s : MachineState) : Prop :=
  BitInv q (setAccumulator initial (s.registers 4)) remaining s ∧
    s.registers 4 = initial.registers 5 ^ s.indices 1

theorem power_width_setup (s : MachineState) (hpc : s.pc = 0) :
    execute powerProgram 7 s = some (widthReady s) := by
  simp [execute, step, powerProgram, hpc, widthReady]

theorem power_width_double (s : MachineState) (hpc : s.pc = 7)
    (hOne : s.indices 3 = 1) (hNeed : ¬s.registers 0 < s.registers 1) :
    execute powerProgram 3 s = some (widthDoubled s) := by
  simp [execute, step, powerProgram, hpc, hOne, hNeed, widthDoubled]

theorem power_width_loop (q : ℕ) (initial : MachineState) (remaining j : ℕ) (s : MachineState)
    (hSum : j + remaining = Nat.clog 2 (q + 1)) (hpc : s.pc = 7) (h : WidthInv q initial j s) :
    ∃ final : MachineState, execute powerProgram (3 * remaining + 1) s = some final ∧
      final.pc = 10 ∧ WidthInv q initial (Nat.clog 2 (q + 1)) final := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = Nat.clog 2 (q + 1) := by omega
    have hStop : s.registers 0 < s.registers 1 := by
      rw [h.encoded, h.width, hj]
      exact_mod_cast width_limit q
    refine ⟨{s with pc := 10}, ?_, rfl, ?_⟩
    · simp [execute, step, powerProgram, hpc, hStop]
    · change WidthInv q initial (Nat.clog 2 (q + 1)) s
      simpa only [hj] using h
  | succ remaining ih =>
    have hj : j < Nat.clog 2 (q + 1) := by omega
    have hNeed : ¬s.registers 0 < s.registers 1 := by
      rw [h.encoded, h.width]
      apply not_lt_of_ge
      exact_mod_cast width_before q j hj
    have he := power_width_double s hpc h.one hNeed
    obtain ⟨final, hf, hp, hi⟩ := ih (j + 1) (widthDoubled s) (by omega) rfl
      (widthDoubled_invariant q j initial s h)
    refine ⟨final, ?_, hp, hi⟩
    rw [show 3 * (remaining + 1) + 1 = 3 + (3 * remaining + 1) by omega,
      execute_add, he, Option.bind_some]
    exact hf

theorem powerReady_execute (s : MachineState) (hpc : s.pc = 10) :
    execute powerProgram 1 s = some (powerReady s) := by
  simp [execute, step, powerProgram, hpc, powerReady, setAccumulator]

theorem powerReady_invariant (q : ℕ) (initial s : MachineState)
    (h : WidthInv q initial (Nat.clog 2 (q + 1)) s) :
    PowerInv q initial (Nat.clog 2 (q + 1)) (powerReady s) := by
  refine ⟨?_, ?_⟩
  · exact bitInv_setAccumulator q _ initial s 1 (width_to_bits q initial s h)
  · simpa [powerReady, setAccumulator, h.accum]

theorem lowPower_execute (s : MachineState) (remaining : ℕ) (hpc : s.pc = 11)
    (hFuel : s.indices 0 = remaining + 1) (hZero : s.indices 2 = 0)
    (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2) (hRealTwo : s.registers 2 = 2)
    (hLow : s.registers 0 < s.registers 1 / 2) :
    execute powerProgram 7 s = some (lowPower s remaining) := by
  simp [execute, step, powerProgram, hpc, hFuel, hZero, hOne, hTwo, hRealTwo, hLow,
    lowPower, lowBit, setAccumulator, Nat.mul_comm, Function.update_idem]
  funext i
  by_cases hi4 : i = 4 <;> by_cases hi1 : i = 1 <;> simp [hi4, hi1]

theorem highPower_execute (s : MachineState) (remaining : ℕ) (hpc : s.pc = 11)
    (hFuel : s.indices 0 = remaining + 1) (hZero : s.indices 2 = 0)
    (hOne : s.indices 3 = 1) (hTwo : s.indices 4 = 2) (hRealTwo : s.registers 2 = 2)
    (hHigh : ¬s.registers 0 < s.registers 1 / 2) :
    execute powerProgram 10 s = some (highPower s remaining) := by
  simp [execute, step, powerProgram, hpc, hFuel, hZero, hOne, hTwo, hRealTwo, hHigh,
    highPower, highBit, setAccumulator, Nat.mul_comm, Function.update_idem]
  funext i
  by_cases hi4 : i = 4 <;> by_cases hi1 : i = 1 <;> by_cases hi0 : i = 0 <;>
    simp [hi4, hi1, hi0]

theorem lowPower_invariant (q remaining : ℕ) (initial s : MachineState)
    (h : PowerInv q initial (remaining + 1) s)
    (hLow : s.registers 0 < s.registers 1 / 2) :
    PowerInv q initial remaining (lowPower s remaining) := by
  have hb := lowBit_invariant q remaining (setAccumulator initial (s.registers 4)) s h.1 hLow
  have hu := bitInv_setAccumulator q remaining _ _ (s.registers 4 * s.registers 4) hb
  refine ⟨?_, ?_⟩
  · change BitInv q (setAccumulator initial (s.registers 4 * s.registers 4)) remaining
      (setAccumulator (lowBit s remaining) (s.registers 4 * s.registers 4))
    simpa only [setAccumulator_idem] using hu
  · change s.registers 4 * s.registers 4 = initial.registers 5 ^ (2 * s.indices 1)
    rw [h.2, show 2 * s.indices 1 = s.indices 1 * 2 by omega, pow_mul, pow_two]

theorem highPower_invariant (q remaining : ℕ) (initial s : MachineState)
    (h : PowerInv q initial (remaining + 1) s)
    (hHigh : ¬s.registers 0 < s.registers 1 / 2) :
    PowerInv q initial remaining (highPower s remaining) := by
  have hb := highBit_invariant q remaining (setAccumulator initial (s.registers 4)) s h.1 hHigh
  have hu := bitInv_setAccumulator q remaining _ _
    (s.registers 4 * s.registers 4 * s.registers 5) hb
  have hBase : s.registers 5 = initial.registers 5 := by
    simpa [setAccumulator] using h.1.highRegisters 5 (by omega)
  refine ⟨?_, ?_⟩
  · change BitInv q (setAccumulator initial (s.registers 4 * s.registers 4 * s.registers 5)) remaining
      (setAccumulator (highBit s remaining) (s.registers 4 * s.registers 4 * s.registers 5))
    simpa only [setAccumulator_idem] using hu
  · change s.registers 4 * s.registers 4 * s.registers 5 =
      initial.registers 5 ^ (2 * s.indices 1 + 1)
    rw [h.2, hBase, pow_succ, show 2 * s.indices 1 = s.indices 1 * 2 by omega,
      pow_mul, pow_two]

theorem power_bits_loop (q : ℕ) (initial : MachineState) (remaining : ℕ) (s : MachineState)
    (hpc : s.pc = 11) (h : PowerInv q initial remaining s) :
    ∃ (t : ℕ) (final : MachineState), execute powerProgram t s = some final ∧
      final.pc = 21 ∧ PowerInv q initial 0 final ∧ t ≤ 10 * remaining + 1 := by
  induction remaining generalizing s with
  | zero =>
    refine ⟨1, {s with pc := 21}, ?_, rfl, ?_, by omega⟩
    · simp [execute, step, powerProgram, hpc, h.1.zero, h.1.fuel]
    · change PowerInv q initial 0 s; exact h
  | succ remaining ih =>
    by_cases hLow : s.registers 0 < s.registers 1 / 2
    · have he := lowPower_execute s remaining hpc h.1.fuel h.1.zero h.1.one h.1.two h.1.realTwo hLow
      obtain ⟨t, final, hf, hp, hi, ht⟩ := ih (lowPower s remaining) rfl
        (lowPower_invariant q remaining initial s h hLow)
      refine ⟨7 + t, final, ?_, hp, hi, by omega⟩
      rw [execute_add, he, Option.bind_some]; exact hf
    · have he := highPower_execute s remaining hpc h.1.fuel h.1.zero h.1.one h.1.two h.1.realTwo hLow
      obtain ⟨t, final, hf, hp, hi, ht⟩ := ih (highPower s remaining) rfl
        (highPower_invariant q remaining initial s h hLow)
      refine ⟨10 + t, final, ?_, hp, hi, by omega⟩
      rw [execute_add, he, Option.bind_some]; exact hf

/-- One fixed program computes a^q from its two ordinary field-register inputs.
    Its input promises only that the exponent word encodes a natural number. -/
theorem powerProgram_correct (q : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hInput : initial.registers 0 = (q : ℝ)) :
    ∃ (t : ℕ) (final : MachineState), execute powerProgram t initial = some final ∧
      Halted powerProgram final ∧ final.pc = 21 ∧
      t ≤ 13 * Nat.clog 2 (q + 1) + 10 ∧
      final.registers 4 = initial.registers 5 ^ q ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 5 ≤ i → final.registers i = initial.registers i) := by
  have hs := power_width_setup initial hpc
  obtain ⟨wide, hw, hpw, hiw⟩ := power_width_loop q initial (Nat.clog 2 (q + 1)) 0
    (widthReady initial) (by omega) rfl (widthReady_invariant q initial hInput)
  have hi := powerReady_execute wide hpw
  obtain ⟨tb, final, hb, hpf, hif, htb⟩ := power_bits_loop q initial (Nat.clog 2 (q + 1))
    (powerReady wide) rfl (powerReady_invariant q initial wide hiw)
  have hr := bit_zero_result q (setAccumulator initial (final.registers 4)) final hif.1
  refine ⟨7 + (3 * Nat.clog 2 (q + 1) + 1) + 1 + tb, final, ?_, ?_, hpf, by omega,
    ?_, hr.1, hif.1.fuel, hr.2.1, hr.2.2, hif.1.memoryFrame, hif.1.metadata, ?_⟩
  · rw [execute_add, execute_add, execute_add, hs, Option.bind_some, hw, Option.bind_some,
      hi, Option.bind_some]; exact hb
  · simp [Halted, hpf, powerProgram]
  · simpa only [hr.1] using hif.2
  · intro i hi5
    simpa [setAccumulator, Function.update_of_ne (by omega : i ≠ 4)] using
      hif.1.highRegisters i (by omega)

theorem powerProgram_in_caller (before after : Program) (stop : Instruction)
    (q : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hInput : initial.registers 0 = (q : ℝ)) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before powerProgram after stop) t initial = some final ∧
      (embedProgram before powerProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 21 ∧ t ≤ 13 * Nat.clog 2 (q + 1) + 10 ∧
      final.registers 4 = initial.registers 5 ^ q ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 5 ≤ i → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨t, result, he, hh, hp, ht, ha, hq, hf, hr0, hr1, hm, hi, hr⟩ :=
    powerProgram_correct q source rfl hInput
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length result, ?_, ?_, ?_, ht, ha, hq, hf, hr0, hr1, hm, hi, hr⟩
  · have h := embedProgram_execute before powerProgram after stop t source result he
    rw [hSource] at h; exact h
  · exact embedProgram_halt_target before powerProgram after stop result hh
  · change before.length + result.pc = _; rw [hp]

def inputPrefix : Program := [.read 0 5 1, .read 5 6 2]

def wordPowerProgram : Program := embedProgram inputPrefix powerProgram [] .halt

theorem wordPowerProgram_length : wordPowerProgram.length = 24 := by decide

def loadedInputs (s : MachineState) : MachineState :=
  {s with
    pc := 2
    registers := Function.update (Function.update s.registers 0 (s.memory (s.indices 5)))
      5 (s.memory (s.indices 6))}

theorem word_load_execute (s : MachineState) (hpc : s.pc = 0) :
    execute wordPowerProgram 2 s = some (loadedInputs s) := by
  simp [execute, step, wordPowerProgram, inputPrefix, embedProgram, hpc, loadedInputs]

/-- Both input loads, all guards and the terminating branch are charged. -/
theorem wordPowerProgram_correct (q : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hWord : initial.memory (initial.indices 5) = (q : ℝ)) :
    ∃ (t : ℕ) (final : MachineState), execute wordPowerProgram t initial = some final ∧
      Halted wordPowerProgram final ∧ final.pc = 23 ∧
      t ≤ 13 * Nat.clog 2 (q + 1) + 12 ∧
      final.registers 4 = initial.memory (initial.indices 6) ^ q ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i = initial.registers i) := by
  have hInput : (loadedInputs initial).registers 0 = (q : ℝ) := by simpa [loadedInputs] using hWord
  obtain ⟨t, final, he, hh, hp, ht, ha, hq, hf, hr0, hr1, hm, hi, hr⟩ :=
    powerProgram_in_caller inputPrefix [] .halt q (loadedInputs initial) rfl hInput
  change execute wordPowerProgram t (loadedInputs initial) = some final at he
  change Halted wordPowerProgram final at hh
  refine ⟨2 + t, final, ?_, hh, ?_, by omega, ?_, hq, hf, hr0, hr1, hm, hi, ?_⟩
  · rw [execute_add, word_load_execute initial hpc, Option.bind_some]; exact he
  · simpa [inputPrefix] using hp
  · simpa [loadedInputs] using ha
  · intro i hi6
    exact (hr i (by omega)).trans (by
      simp [loadedInputs, Function.update_of_ne (by omega : i ≠ 0),
        Function.update_of_ne (by omega : i ≠ 5)])

theorem wordPowerProgram_in_caller (before after : Program) (stop : Instruction)
    (q : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hWord : initial.memory (initial.indices 5) = (q : ℝ)) :
    ∃ (t : ℕ) (final : MachineState),
      execute (embedProgram before wordPowerProgram after stop) t initial = some final ∧
      (embedProgram before wordPowerProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 23 ∧ t ≤ 13 * Nat.clog 2 (q + 1) + 12 ∧
      final.registers 4 = initial.memory (initial.indices 6) ^ q ∧ final.indices 1 = q ∧
      final.indices 0 = 0 ∧ final.registers 0 = 0 ∧ final.registers 1 = 1 ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i = initial.registers i) := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨t, result, he, hh, hp, ht, ha, hq, hf, hr0, hr1, hm, hi, hr⟩ :=
    wordPowerProgram_correct q source rfl hWord
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length result, ?_, ?_, ?_, ht, ha, hq, hf, hr0, hr1, hm, hi, hr⟩
  · have h := embedProgram_execute before wordPowerProgram after stop t source result he
    rw [hSource] at h; exact h
  · exact embedProgram_halt_target before wordPowerProgram after stop result hh
  · change before.length + result.pc = _; rw [hp]

end NLAScalarIntegerPower

end

/-! Attributed exact finite rational matrix rank scheme below2.38; six-kernel-checked standalone, uniform RAM bridge separate. -/

noncomputable section

namespace NLAFastRationalMatrix

open OAI.MatrixMultiplication.AuxiliarySeparation
open OAI.MatrixMultiplication.Foundation

theorem rational_exponent_le_nine_quarters : exactRankExponent ℚ ≤ (9 : ℝ) / 4 := by
  exact (exactRankExponent_le_algebraicClosure ℚ).trans
    (exactRankExponent_le_nine_quarters (K := AlgebraicClosure ℚ))

theorem exists_fixed_rational_block : ∃ q R : ℕ, 2 ≤ q ∧
    Tensor.RankAtMost (matrixMultiplicationTensor (K := ℚ) q q q) R ∧
      (R : ℝ) < (q : ℝ) ^ (119 / 50 : ℝ) := by
  have h : exactRankExponent ℚ < (119 / 50 : ℝ) :=
    lt_of_le_of_lt rational_exponent_le_nine_quarters (by norm_num)
  obtain ⟨q, hq, hR⟩ := exists_exactMatrixRank_lt_rpow (K := ℚ) h
  exact ⟨q, exactMatrixRank ℚ q, hq, exactMatrixRank_spec q, hR⟩

end NLAFastRationalMatrix

end
