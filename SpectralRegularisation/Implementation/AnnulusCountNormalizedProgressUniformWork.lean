module

/- Proof-only supplementary endpoint; unchanged previously frozen actual code. -/
/- Separately versioned count-slot normalization. Reuses ROOT AnnulusUniformTriageExecutionWork
static control, proof architecture and mathematical contracts with attribution.
Only the imported triage kernel is replaced by its proved tail-normalized version;
all original ROOT source files stay byte-identical. No duplicate old math credit. -/
/- Complete single-centre raw-coefficient program with all degree-dependent
   target counts computed by charged code. The only inputs are ordinary degree,
   source/arena/precision/centre words and polynomial coefficient words.
   Median/three-shell iteration, root matching and recovery are later stages. -/
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedUniformProgramWork
public import SpectralRegularisation.Implementation.AnnulusTargetCountExecutionWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedProgressExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedProgressUniform
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAAnnulusTargetCounts NLAAnnulusTargetCountMachine NLAAnnulusTargetCountExecution
  NLAAnnulusCountNormalizedProgram NLAAnnulusCountNormalizedUniformProgram NLAAnnulusCountNormalizedOutcome
  NLARootRadiusEndpointContract NLARootRadiusEndpoints
open scoped BigOperators

theorem uniformProgram_correct (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 0=m) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
    ∃ roots : Fin m → ℂ, p=∏ i, (X-C (roots i)) ∧
      Monotone (fun i => ‖roots i-c‖) ∧ (∀ i, ‖roots i‖ ≤ 1) ∧
    ∃ ticks final, execute (uniformProgram radix) ticks initial=some final ∧
      Halted (uniformProgram radix) final ∧
      final.pc=targetProgram.length+(triageProgram radix).length ∧
      ticks ≤ NLAReadOnlyRadiiSetup.clock radix m B+13*Nat.clog 2 (B+4)+17*m+
        9*(targetUpper m+1-targetLower m)+130 ∧
      final.indices 4401=targetLower m ∧ final.indices 4402=targetUpper m ∧
      final.indices 15=out.leftBase ∧ final.indices 16=out.rightBase ∧
      NLAAnnulusQuerySetup.Cache m source arena B out.leftBase out.rightBase final ∧
      (⟨final.registers 4600,final.registers 4601⟩ : ℂ)=c ∧
      (∀ i : Fin m, EndpointSpec m B ‖roots i-c‖
        (final.memory (out.leftBase+i.val)) (final.memory (out.rightBase+i.val))) ∧
      Monotone (fun i : Fin m => final.memory (out.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (out.rightBase+i.val)) ∧
      (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
      (∀ x, x < arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x →
        final.memory x=initial.memory x) ∧
      (∀ i, (4420 ≤ i ∧ i < 4600) ∨ 4620 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 252 ≤ i → i≠4600 → i≠4601 → final.registers i=initial.registers i) ∧
      GeometricOutcome m B (targetLower m) (targetUpper m) (fun i => ‖roots i-c‖)
        (max (1+‖c‖) (4*threshold B)) final ∧
      (final.indices 3=0 → 0<final.memory (out.leftBase+(targetLower m-1))) := by
  obtain ⟨paramTicks,paramResult,hParams,hParamHalt,hParamClock,hCount,hDegreeCache,hG,hH,
      hParamMemory,hParamReals,hPointers,hParamHigh⟩ := targetProgram_correct m hm initial hpc hM
  let afterParams : MachineState := {paramResult with pc:=targetProgram.length}
  have heParams : execute (uniformProgram radix) (paramTicks+1) initial=some afterParams :=
    first_call radix initial paramResult paramTicks hParams hParamHalt
  let start : MachineState := {afterParams with pc:=0}
  have hStartMemory : start.memory=initial.memory := hParamMemory
  have hStartReals : start.registers=initial.registers := hParamReals
  obtain ⟨hg,hgh,hhm,hSum⟩ := targets_balanced m hm
  obtain ⟨roots,hFactor,hOrder,hRoots,queryTicks,result,hQuery,hQueryHalt,hQueryPc,hQueryClock,
      hLeft,hRight,hCache,hCenterResult,hSpec,hMonoL,hMonoU,hOriginal,hMemory,hIndices,hReals,hOutcome,hProgress⟩ :=
    NLAAnnulusCountNormalizedProgressExecution.triageProgram_correct radix m B source arena (targetLower m) (targetUpper m)
      hRadix hm hg hgh hhm p c hMonic hDegree hDisk hCenter hSeparate start rfl hCount
      ((hPointers 15 (by decide)).trans hSource) ((hPointers 17 (by decide)).trans hArena)
      ((hPointers 197 (by decide)).trans hB) hG hH
      (by simpa only [hStartReals] using hCenterWords) (by simpa only [hStartMemory] using hWords)
  let final : MachineState := {result with pc:=targetProgram.length+(triageProgram radix).length}
  have heQuery : execute (uniformProgram radix) (queryTicks+1) afterParams=some final :=
    second_call radix afterParams result rfl queryTicks hQuery hQueryHalt
  refine ⟨roots,hFactor,hOrder,hRoots,(paramTicks+1)+(queryTicks+1),final,?_,
    uniformProgram_halted radix final rfl,rfl,by omega,?_,?_,hLeft,hRight,
    NLAAnnulusQuerySetup.Cache.transfer m source arena B _ _ hCache (fun _ _ => rfl),
    hCenterResult,hSpec,hMonoL,hMonoU,hOriginal,?_,?_,?_,hOutcome,hProgress⟩
  · rw [execute_add,heParams,Option.bind_some]
    exact heQuery
  · exact (hIndices 4401 (Or.inl ⟨by decide,by decide⟩)).trans hG
  · exact (hIndices 4402 (Or.inl ⟨by decide,by decide⟩)).trans hH
  · intro x hx
    exact (hMemory x hx).trans (congrFun hStartMemory x)
  · intro i hi
    have hRaw : (4210 ≤ i ∧ i < 4600) ∨ 4620 ≤ i := by omega
    have hHigh : 4420 ≤ i := by omega
    exact (hIndices i hRaw).trans (hParamHigh i hHigh)
  · intro i hi h4600 h4601
    exact (hReals i hi h4600 h4601).trans (congrFun hStartReals i)

end NLAAnnulusCountNormalizedProgressUniform
end
