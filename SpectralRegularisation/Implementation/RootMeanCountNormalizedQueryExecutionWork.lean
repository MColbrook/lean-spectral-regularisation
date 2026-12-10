module

/- Separately versioned count-slot normalization. Reuses ROOT RootMeanQueryExecutionWork
static control, proof architecture and mathematical contracts with attribution.
Only the imported triage kernel is replaced by its proved tail-normalized version;
all original ROOT source files stay byte-identical. No duplicate old math credit. -/
public import SpectralRegularisation.Implementation.RootMeanCountNormalizedQueryProgramWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedUniformExecutionWork

@[expose] public section

/-! Ordinary-input first query for the bounded-degree path. The program
derives the centre from coefficient memory and computes both target counts.
This is the first query; the two offset queries and final branch controller
are separate. No prepared centre, target counts, root list or trace is input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootMeanCountNormalizedQueryExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootMeanMachine NLARootMeanCountNormalizedQueryProgram NLARootMeanAlgebra NLARootShellMass
  NLAAnnulusTargetCounts NLAAnnulusCountNormalizedUniformProgram NLAAnnulusCountNormalizedOutcome
  NLARootRadiusEndpointContract NLARootRadiusEndpoints
open scoped BigOperators

theorem meanQueryProgram_correct (radix m B source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (hSmall : m ≤ 200) (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    let out:=NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
    ∃ roots : Fin m → ℂ, p=∏ i, (X-C (roots i)) ∧
      Monotone (fun i => ‖roots i-rootMean roots‖) ∧ (∀ i, ‖roots i‖ ≤ 1) ∧ ‖rootMean roots‖ ≤ 1 ∧
    ∃ ticks final, execute (meanQueryProgram radix) ticks initial=some final ∧
      Halted (meanQueryProgram radix) final ∧
      final.pc=meanProgram.length+NLAAnnulusTargetCountMachine.targetProgram.length+
        (NLAAnnulusCountNormalizedProgram.triageProgram radix).length ∧
      ticks ≤ NLAReadOnlyRadiiSetup.clock radix m B+13*Nat.clog 2 (B+4)+17*m+9*(m-1)+145 ∧
      final.indices 4401=1 ∧ final.indices 4402=m-1 ∧ final.indices 15=out.leftBase ∧ final.indices 16=out.rightBase ∧
      NLAAnnulusQuerySetup.Cache m source arena B out.leftBase out.rightBase final ∧
      (⟨final.registers 4600,final.registers 4601⟩ : ℂ)=rootMean roots ∧
      (∀ i : Fin m, EndpointSpec m B ‖roots i-rootMean roots‖
        (final.memory (out.leftBase+i.val)) (final.memory (out.rightBase+i.val))) ∧
      Monotone (fun i : Fin m => final.memory (out.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (out.rightBase+i.val)) ∧
      (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
      (∀ x, x < arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, ((4420 ≤ i ∧ i < 4600) ∨ 4620 ≤ i) → (i < 4800 ∨ 4804 ≤ i) → final.indices i=initial.indices i) ∧
      (∀ i, 252 ≤ i → i≠4600 → i≠4601 → final.registers i=initial.registers i) ∧
      GeometricOutcome m B 1 (m-1) (fun i => ‖roots i-rootMean roots‖)
        (max (1+‖rootMean roots‖) (4*threshold B)) final := by
  have hmPos : 0 < m := by omega
  obtain ⟨baseRoots,hBaseFactor,hBaseUnit,middle,hMeanRun,hMeanHalt,hMeanPc,hMeanValue,hMeanBound,
      hMeanMemory,hMeanIndices,hMeanReals⟩:=
    meanProgram_correct m source hmPos p hMonic hDegree hDisk initial hpc hM hSource hWords
  let afterMean : MachineState:={middle with pc:=meanProgram.length}
  let start : MachineState:={afterMean with pc:=0}
  have hStartMemory : start.memory=initial.memory := hMeanMemory
  have hStartCount : start.indices 0=m := (hMeanIndices 0 (Or.inl (by decide))).trans hM
  have hStartSource : start.indices 15=source := (hMeanIndices 15 (Or.inl (by decide))).trans hSource
  have hStartArena : start.indices 17=arena := (hMeanIndices 17 (Or.inl (by decide))).trans hArena
  have hStartB : start.indices 197=B := (hMeanIndices 197 (Or.inl (by decide))).trans hB
  have hCentreWords : (⟨start.registers 0,start.registers 1⟩ : ℂ)=rootMean baseRoots := hMeanValue
  have hCentreBound : ‖rootMean baseRoots‖ ≤ 16 := (mean_norm_le_one baseRoots hmPos hBaseUnit).trans (by norm_num)
  obtain ⟨roots,hFactor,hOrder,hUnit,queryTicks,result,hQuery,hQueryHalt,hQueryPc,hQueryClock,
      hG,hH,hLeft,hRight,hCache,hCentre,hSpec,hMonoL,hMonoU,hOriginal,hMemory,hIndices,hReals,hOutcome⟩:=
    NLAAnnulusCountNormalizedUniformExecution.uniformProgram_correct radix m B source arena hRadix hm
      p (rootMean baseRoots) hMonic hDegree hDisk hCentreBound hSeparate start rfl
      hStartCount hStartSource hStartArena hStartB hCentreWords
      (by simpa only [hStartMemory] using hWords)
  have hMeanEq : rootMean baseRoots=rootMean roots :=
    (mean_eq_subleading p baseRoots hmPos hBaseFactor).trans (mean_eq_subleading p roots hmPos hFactor).symm
  obtain ⟨hTargetG,hTargetH⟩:=small_targets m hSmall
  have hDiff : targetUpper m+1-targetLower m=m-1 := by rw [hTargetG,hTargetH];omega
  rw [hDiff] at hQueryClock
  rw [hTargetG] at hG
  rw [hTargetH] at hH
  let final:=relocateState meanProgram.length result
  have hFirst : execute (meanQueryProgram radix) 15 initial=some afterMean :=
    mean_call radix initial middle 14 hMeanRun hMeanHalt
  have hSecond : execute (meanQueryProgram radix) queryTicks afterMean=some final :=
    query_call radix afterMean result rfl queryTicks hQuery
  refine ⟨roots,hFactor,?_,hUnit,mean_norm_le_one roots hmPos hUnit,15+queryTicks,final,?_,
    query_halted radix result hQueryHalt,?_,by omega,hG,hH,hLeft,hRight,
    NLAAnnulusQuerySetup.Cache.transfer m source arena B _ _ hCache (fun _ _ => rfl),
    ?_,?_,hMonoL,hMonoU,hOriginal,?_,?_,?_,?_⟩
  · simpa only [hMeanEq] using hOrder
  · rw [execute_add,hFirst,Option.bind_some]
    exact hSecond
  · simpa only [final,relocateState,Nat.add_assoc] using congrArg (meanProgram.length+·) hQueryPc
  · simpa only [hMeanEq,final,relocateState] using hCentre
  · simpa only [hMeanEq,final,relocateState] using hSpec
  · intro x hx
    exact (hMemory x hx).trans (congrFun hStartMemory x)
  · intro i hi hFrame
    exact (hIndices i hi).trans (hMeanIndices i hFrame)
  · intro i hi h4600 h4601
    exact (hReals i hi h4600 h4601).trans (hMeanReals i (by omega))
  · change GeometricOutcome m B 1 (m-1) (fun i => ‖roots i-rootMean roots‖)
      (max (1+‖rootMean roots‖) (4*threshold B)) result
    simpa only [hTargetG,hTargetH,hMeanEq] using hOutcome

end NLARootMeanCountNormalizedQueryExecution
end
