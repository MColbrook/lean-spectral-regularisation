module

/- The whole fixed raw-polynomial program, including every child trace,
   computed exponent/hull, derived disjoint allocation and endpoint arrays.
   The zero/nonzero root partition below is ghost interpretation only.
   Reuses the separately checked Graeffe-hull and full-array implementations. -/
public import SpectralRegularisation.Implementation.PolynomialRadiiSetupWork
public import SpectralRegularisation.Implementation.RootPowerBoundsWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace NLAPolynomialRadiiExecution
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialRadiiProgram NLAPolynomialRadiiSetup NLAHullRadiusArrayLoop
open NLAHullRadiusCompletion NLARootRadiusEndpointContract NLARootRadiusNumerics
open NLARootRadiusEndpoints NLARootZeroSplit NLARootSquaringSchedule
open scoped BigOperators

def outputLayout (radix m B arena : ℕ) : ArrayInputs :=
  layoutInputs m B (rootPower m) (NLAGraeffeHullExecution.hullBase radix (m+1) arena)

def clock (radix m B : ℕ) : ℕ :=
  NLAGraeffeHullExecution.clock radix m+30000*m*(Nat.clog 2 m+Nat.clog 2 (B+2)+1)^2+22

theorem radiiProgram_correct (radix m B source arena : ℕ) (hRadix : 2  ≤  radix) (hm : 2  ≤  m)
    (p : ℂ[X]) (roots : Fin m → ℂ) (hFactor : p=∏ i, (X-C (roots i)))
    (hOrder : Monotone (fun i => ‖roots i‖)) (hCap : ∀ i, ‖roots i‖ ≤ 17)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=0)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hWords : ∀ i < m+1, NLAPolynomialDegree.readComplex initial.memory source i=p.coeff i) :
    let c := outputLayout radix m B arena
    ∃ steps final, execute (radiiProgram radix) steps initial=some final ∧
      Halted (radiiProgram radix) final ∧ final.pc=address radix 4 ∧
      final.indices 3518=c.leftBase ∧ final.indices 3519=c.rightBase ∧ final.indices 3520=c.workBase ∧
      (∀ i < zeroCount roots, final.memory (c.leftBase+i)=0 ∧
        final.memory (c.rightBase+i)=(1+relativeRadiusError m)*NLARootRadiusEndpoints.threshold B) ∧
      (∀ i < m, EndpointSpec m B (joinedRadius (zeroCount roots) (positiveRoots roots) i)
        (final.memory (c.leftBase+i)) (final.memory (c.rightBase+i))) ∧
      Monotone (fun i : Fin m => final.memory (c.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (c.rightBase+i.val)) ∧
      (∃ cut ≤ m,
        (∀ i < cut, final.memory (c.leftBase+i)=0 ∧
          final.memory (c.rightBase+i)=(1+relativeRadiusError m)*NLARootRadiusEndpoints.threshold B) ∧
        (∀ i, cut ≤ i → i < m → 0 < final.memory (c.leftBase+i) ∧
          final.memory (c.rightBase+i)/final.memory (c.leftBase+i) ≤ 1+4*relativeRadiusError m)) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ c.workBase+Nat.clog 2 (B+9)+1 ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 3521 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 235 ≤ r → final.registers r=initial.registers r) ∧ steps ≤ clock radix m B := by
  let c := outputLayout radix m B arena
  let cached := prepared radix 0 cacheAssignments initial
  have hCachedRun : execute (radiiProgram radix) 8 initial=some cached := by
    exact setup_execution radix 0 cacheAssignments (by decide) rfl initial (by simpa [address] using hpc)
  have hCachedIndex (r : ℕ) (hr : r ∉ [3509,3510,3511,3512,3513,3515,3516]) :
      cached.indices r=initial.indices r := by
    apply setup_index
    simpa [cacheAssignments,destination,and_assoc,and_comm,and_left_comm] using hr
  have hCachedValues := cache_values m B source arena {initial with pc := 0} hCount hSource hArena hB
  change cached.indices 3510=m ∧ cached.indices 3511=arena ∧ cached.indices 3512=source ∧
    cached.indices 3509=B ∧ cached.indices 3513=m+1 ∧ cached.indices 3515=0 ∧ cached.indices 3516=1 at hCachedValues
  obtain ⟨tg,g,vertices,heG,hhG,htG,hN,hLength,hH,hRep,hHull,hLengthBound,hPositive,hCoefficients,
      hMemoryG,hIndicesG,hRegistersG⟩ :=
    NLAGraeffeHullExecution.program_correct radix m source arena hRadix p roots hFactor hSeparate
      {cached with pc := 0} rfl
      ((hCachedIndex 0 (by simp)).trans hCount) ((hCachedIndex 15 (by simp)).trans hSource)
      ((hCachedIndex 17 (by simp)).trans hArena)
      (by simpa only [cached,setup_memory] using hWords)
  let afterHull := returned radix 1 g
  have hHullRun : execute (radiiProgram radix) (tg+1) cached=some afterHull :=
    execute_call radix 1 (NLAGraeffeHullExecution.program radix) (by decide) rfl cached g rfl tg heG hhG
  let ready := prepared radix 2 arrayAssignments afterHull
  have hReadyRun : execute (radiiProgram radix) 12 afterHull=some ready := by
    exact setup_execution radix 2 arrayAssignments (by decide) rfl afterHull rfl
  have hReadyValues := array_values m B (rootPower m)
      (NLAGraeffeHullExecution.hullBase radix (m+1) arena) {afterHull with pc := 0}
      ((hIndicesG 3510 (by decide)).trans hCachedValues.1)
      ((hIndicesG 3509 (by decide)).trans hCachedValues.2.2.2.1)
      ((hIndicesG 3513 (by decide)).trans hCachedValues.2.2.2.2.1)
      ((hIndicesG 3515 (by decide)).trans hCachedValues.2.2.2.2.2.1) hN hH
  change ready.indices 195=c.m ∧ ready.indices 197=c.B ∧ ready.indices 190=c.N ∧
    ready.indices 198=c.leftBase ∧ ready.indices 199=c.rightBase ∧ ready.indices 196=c.workBase ∧
    ready.indices 3518=c.leftBase ∧ ready.indices 3519=c.rightBase ∧ ready.indices 3520=c.workBase at hReadyValues
  have hReadyIndex (r : ℕ) (hr : r ∉ [190,195,196,197,198,199,3514,3517,3518,3519,3520]) :
      ready.indices r=g.indices r := by
    apply setup_index
    simpa [arrayAssignments,destination,and_assoc,and_comm,and_left_comm] using hr
  have hReadyRep : NLAHullWordStack.StackRep ready.memory c.stackBase vertices := by
    change NLAHullWordStack.StackRep (prepared radix 2 arrayAssignments afterHull).memory _ vertices
    rw [setup_memory]
    exact hRep
  have hFullHull : vertices.map NLAHullWordStack.toLogVertex=
      (NLACoefficientHull.coefficientHull (NLAMahlerTropicalBand.rootProduct (1:ℂ)
        (fun j => positiveRoots roots j^c.N))).map (NLAHullIndexShift.shift (zeroCount roots)) := by
    simpa only [c,outputLayout,layoutInputs,powerFactor,NLAMahlerTropicalBand.rootProduct,map_one,one_mul] using hHull
  have hLayout := layout_properties m B (rootPower m)
    (NLAGraeffeHullExecution.hullBase radix (m+1) arena) vertices.length hLengthBound
  have hRange := NLARootPowerBounds.rootPower_range m (by omega)
  obtain ⟨ta,a,heA,hhA,hpcA,hZeroA,hSpecA,hMonoLA,hMonoUA,hCutA,hMemoryA,hIndicesA,hRegistersA,htA⟩ :=
    completionProgram_correct c hm hRange.1 hRange.2 (nonzeroIndices roots).card (zeroCount roots)
      (count_balance roots) 1 (by norm_num) (positiveRoots roots) (positiveRoots_ne_zero roots)
      (positiveRoots_log_monotone roots hOrder) (fun j => hCap _) vertices hFullHull
      (fun v hv => (hPositive v hv).1) hLayout.1 hLayout.2.1 hLayout.2.2.1 hLayout.2.2.2
      {ready with pc := 0} rfl ((hReadyIndex 170 (by simp)).trans hLength)
      ((hReadyIndex 171 (by simp)).trans hH) hReadyValues.2.2.1 hReadyValues.1
      hReadyValues.2.2.2.2.2.1 hReadyValues.2.1 hReadyValues.2.2.2.1 hReadyValues.2.2.2.2.1 hReadyRep
  let final := returned radix 3 a
  have hArrayRun : execute (radiiProgram radix) (ta+1) ready=some final :=
    execute_call radix 3 NLAHullRadiusCompletionProgram.completionProgram (by decide) rfl ready a rfl ta heA hhA
  have hTrace : execute (radiiProgram radix) (8+(tg+1)+12+(ta+1)) initial=some final := by
    rw [execute_add,execute_add,execute_add,hCachedRun,Option.bind_some,hHullRun,
      Option.bind_some,hReadyRun,Option.bind_some,hArrayRun]
  have hFrame (x : ℕ) (hx : x < source ∨ source+2*(m+1) ≤ x)
      (hy : x < arena ∨ c.workBase+Nat.clog 2 (B+9)+1 ≤ x) : final.memory x=initial.memory x := by
    have hHAbove : arena ≤ NLAGraeffeHullExecution.hullBase radix (m+1) arena := by
      unfold NLAGraeffeHullExecution.hullBase
      omega
    have hWhole : x < arena ∨ NLAGraeffeHullExecution.hullBase radix (m+1) arena+
        2*(m+1)+2*m+Nat.clog 2 (B+9)+1 ≤ x := by
      simpa only [c,outputLayout,layoutInputs] using hy
    have hW : OutsideWork c x := by
      dsimp only [OutsideWork,c,outputLayout,layoutInputs]
      omega
    have hL : x < c.leftBase ∨ c.leftBase+c.m ≤ x := by
      dsimp only [c,outputLayout,layoutInputs]
      omega
    have hU : x < c.rightBase ∨ c.rightBase+c.m ≤ x := by
      dsimp only [c,outputLayout,layoutInputs]
      omega
    have hArenaFrame : x < arena ∨ arena+NLAGraeffeProgramExecution.arenaWords radix (m+1) ≤ x := by
      unfold NLAGraeffeHullExecution.hullBase at hWhole
      omega
    have hHullFrame : x < NLAGraeffeHullExecution.hullBase radix (m+1) arena ∨
        NLAGraeffeHullExecution.hullBase radix (m+1) arena+2*(m+1) ≤ x := by omega
    exact (hMemoryA x hW hL hU).trans
      ((congrFun (setup_memory radix 2 arrayAssignments afterHull) x).trans
        ((hMemoryG x hx hArenaFrame hHullFrame).trans (congrFun (setup_memory radix 0 cacheAssignments initial) x)))
  refine ⟨8+(tg+1)+12+(ta+1),final,hTrace,program_halted radix final rfl,rfl,
    (hIndicesA 3518 (by decide)).trans hReadyValues.2.2.2.2.2.2.1,
    (hIndicesA 3519 (by decide)).trans hReadyValues.2.2.2.2.2.2.2.1,
    (hIndicesA 3520 (by decide)).trans hReadyValues.2.2.2.2.2.2.2.2,
    hZeroA,hSpecA,hMonoLA,hMonoUA,hCutA,hFrame,?_,?_,?_⟩
  · intro r hr
    exact (hIndicesA r (by omega)).trans
      ((setup_high_frame radix 2 arrayAssignments afterHull (Or.inr rfl) r hr).trans
        ((hIndicesG r (by omega)).trans (setup_high_frame radix 0 cacheAssignments initial (Or.inl rfl) r hr)))
  · intro r hr
    exact (hRegistersA r (by omega)).trans
      ((congrFun (setup_registers radix 2 arrayAssignments afterHull) r).trans
        ((hRegistersG r hr).trans (congrFun (setup_registers radix 0 cacheAssignments initial) r)))
  · change ta ≤ 30000*m*(Nat.clog 2 m+Nat.clog 2 (B+2)+1)^2 at htA
    unfold clock
    omega

end NLAPolynomialRadiiExecution
end
