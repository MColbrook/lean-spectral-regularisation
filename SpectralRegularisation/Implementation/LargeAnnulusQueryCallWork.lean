module

public import SpectralRegularisation.Implementation.LargeAnnulusIterationProgramWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedUniformExecutionWork

@[expose] public section

/-! Actual normalized queries inside the large-degree iteration. The finite
root order, endpoint words, source cache and geometric alternatives below
are postconditions of ordinary coefficient input. They are never supplied
as an execution oracle to query_call. The structure and prefix-composition
pattern reuse SmallAnnulusCountNormalizedQueryCallWork with attribution. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusQueryCall
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALargeAnnulusIterationProgram NLAAnnulusCountNormalizedOutcome
  NLAAnnulusTargetCounts NLARootRadiusEndpointContract NLARootRadiusEndpoints
open scoped BigOperators

def queryClock (radix m B : ℕ) : ℕ :=
  NLAReadOnlyRadiiSetup.clock radix m B+13*Nat.clog 2 (B+4)+17*m+
    9*(targetUpper m+1-targetLower m)+130

structure QueryFacts (radix m B source arena : ℕ) (p : ℂ[X])
    (roots : Fin m → ℂ) (c : ℂ) (initial final : MachineState) : Prop where
  factor : p=∏ i, (X-C (roots i))
  order : Monotone (fun i => ‖roots i-c‖)
  unit : ∀ i, ‖roots i‖ ≤ 1
  left : final.indices 15=(NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))).leftBase
  right : final.indices 16=(NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))).rightBase
  cache : NLAAnnulusQuerySetup.Cache m source arena B
    (NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))).leftBase
    (NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))).rightBase final
  centre : (⟨final.registers 4600,final.registers 4601⟩ : ℂ)=c
  endpoints : ∀ i : Fin m, EndpointSpec m B ‖roots i-c‖
    (final.memory ((NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))).leftBase+i.val))
    (final.memory ((NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))).rightBase+i.val))
  lower_monotone : Monotone (fun i : Fin m => final.memory
    ((NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))).leftBase+i.val))
  upper_monotone : Monotone (fun i : Fin m => final.memory
    ((NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))).rightBase+i.val))
  target_low : final.indices 4401=targetLower m
  target_high : final.indices 4402=targetUpper m
  words : ∀ i < m+1, readComplex final.memory source i=p.coeff i
  memory_frame : ∀ x, x<arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x →
    final.memory x=initial.memory x
  index_frame : ∀ i, 4805 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i, 4800 ≤ i → final.registers i=initial.registers i
  geometric : GeometricOutcome m B (targetLower m) (targetUpper m) (fun i => ‖roots i-c‖)
    (max (1+‖c‖) (4*threshold B)) final

theorem QueryFacts.prefix {radix m B source arena : ℕ} {p : ℂ[X]}
    {roots : Fin m → ℂ} {c : ℂ} {initial middle final : MachineState}
    (h : QueryFacts radix m B source arena p roots c middle final)
    (hMemory : ∀ x, x<arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x →
      middle.memory x=initial.memory x)
    (hIndices : ∀ i, 4805 ≤ i → middle.indices i=initial.indices i)
    (hReals : ∀ i, 4800 ≤ i → middle.registers i=initial.registers i) :
    QueryFacts radix m B source arena p roots c initial final := by
  exact ⟨h.factor,h.order,h.unit,h.left,h.right,h.cache,h.centre,h.endpoints,
    h.lower_monotone,h.upper_monotone,h.target_low,h.target_high,h.words,
    fun x hx => (h.memory_frame x hx).trans (hMemory x hx),
    fun i hi => (h.index_frame i hi).trans (hIndices i hi),
    fun i hi => (h.real_frame i hi).trans (hReals i hi),h.geometric⟩

theorem query_call (radix b m B source arena : ℕ) (hb : b=0 ∨ b=2 ∨ b=4)
    (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hCentreBound : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState)
    (hpc : initial.pc=address radix b) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    ∃ roots : Fin m → ℂ, ∃ ticks final,
      execute (iterationProgram radix) ticks initial=some final ∧ ticks ≤ queryClock radix m B+1 ∧
      QueryFacts radix m B source arena p roots c initial final ∧ final.pc=nextAddress radix b final ∧
      (∀ i, 252 ≤ i → i≠4600 → i≠4601 → final.registers i=initial.registers i) := by
  obtain ⟨roots,hFactor,hOrder,hUnit,ticks,result,hRun,hHalt,hPc,hClock,
    hG,hH,hLeft,hRight,hCache,hSaved,hSpec,hMonoL,hMonoU,hOriginal,hMemory,hIndices,hReals,hOutcome⟩:=
    NLAAnnulusCountNormalizedUniformExecution.uniformProgram_correct radix m B source arena hRadix hm
      p c hMonic hDegree hDisk hCentreBound hSeparate {initial with pc:=0} rfl
      hM hSource hArena hB hCentre hWords
  have hBlock : block radix b=call radix b (NLAAnnulusCountNormalizedUniformProgram.uniformProgram radix) := by
    rcases hb with rfl|rfl|rfl <;> rfl
  let final:=returned radix b result
  refine ⟨roots,ticks+1,final,execute_call radix b _ (by omega) hBlock initial result hpc ticks hRun hHalt,
    ?_,?_,rfl,?_⟩
  · simpa only [queryClock] using Nat.add_le_add_right hClock 1
  · refine ⟨hFactor,hOrder,hUnit,hLeft,hRight,
      NLAAnnulusQuerySetup.Cache.transfer _ _ _ _ _ _ hCache (fun _ _ => rfl),
      hSaved,hSpec,hMonoL,hMonoU,hG,hH,hOriginal,hMemory,?_,?_,?_⟩
    · intro i hi
      exact hIndices i (Or.inr (by omega))
    · intro i hi
      exact hReals i (by omega) (by omega) (by omega)
    · change GeometricOutcome m B (targetLower m) (targetUpper m) (fun i => ‖roots i-c‖)
        (max (1+‖c‖) (4*threshold B)) result
      exact hOutcome
  · intro i hi h4600 h4601
    exact hReals i hi h4600 h4601

end NLALargeAnnulusQueryCall
end
