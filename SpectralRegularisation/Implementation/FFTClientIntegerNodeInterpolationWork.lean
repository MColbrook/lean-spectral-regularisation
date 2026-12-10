module

/- Attributed source port of IntegerNodeInterpolationWork; original pinned source SHA256 e299f365c23e8924d5b597eddc6703c5c0564e5f76612c499d9c8a4564943e52. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.IntegerNodeTableWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationExecutionWork

@[expose] public section

/-! Actual construction of rational interpolation nodes followed by the
executed scalar interpolation client. The input is an ordinary value array;
no point table, distinctness certificate or interpolant is a runtime input.
The fixed radix precedes every runtime dimension and memory address. -/
noncomputable section
namespace NLAFFTClientIntegerNodeInterpolation
open DeterministicSpectralRegularisation NLAIntegerNodeTable

def bridge : Program := [
  .indexLiteral 1 0 13,
  .indexAdd 4 16 1 14,
  .indexAdd 16 15 1 15,
  .indexAdd 15 4 1 16]

def nodePrefix : Program :=
  nodeProgram.map (relocateInstruction 0 (.copy 0 0 12)) ++ bridge

def program (k : ℕ) : Program :=
  embedProgram nodePrefix (NLAFFTClientPolynomialInterpolationProgram.rootProgram k) [] .halt

theorem prefix_length : nodePrefix.length=16 := by
  simp [nodePrefix,bridge,nodeProgram_length]

theorem program_at_nodes (k : ℕ) :
    program k = embedProgram [] nodeProgram
      (bridge ++ (NLAFFTClientPolynomialInterpolationProgram.rootProgram k).map
        (relocateInstruction 16 .halt)) (.copy 0 0 12) := by
  simp only [program,embedProgram,prefix_length,List.append_nil,
    List.length_nil,List.nil_append]
  simp only [nodePrefix,List.append_assoc]

def bridged (s : MachineState) : MachineState :=
  {s with
    pc := 16
    indices := Function.update (Function.update (Function.update
      (Function.update s.indices 1 0) 4 (s.indices 16)) 16 (s.indices 15)) 15 (s.indices 16)}

/-- The replaced node halt and every metadata move are actually executed. -/
theorem bridge_execute (k : ℕ) (s : MachineState) (hpc : s.pc=11) :
    execute (program k) 5 s = some (bridged s) := by
  simp [execute,step,program,embedProgram,nodePrefix,bridge,nodeProgram,hpc,bridged,
    relocateInstruction]

theorem natural_nodes_distinct (m : ℕ) :
    Set.InjOn (fun j : ℕ => (j : ℂ)) (↑(Finset.range m)) := by
  intro i hi j hj h
  change (i : ℂ) = (j : ℂ) at h
  exact_mod_cast h

/-- ONE fixed program per fixed scalar radix: ordinary stored values to
the coefficients of their rational-node interpolant, with all setup charged. -/
theorem program_correct (k m valuesBase nodeBase B : ℕ) (hk : 32≤k)
    (values : ℕ → ℂ) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 0=m) (hValuesBase : s.indices 15=valuesBase)
    (hNodeBase : s.indices 16=nodeBase) (hB : s.indices 17=B)
    (hBeforeNodes : valuesBase+2*m≤nodeBase) (hBeforeArena : nodeBase+2*m≤B)
    (hValues : ∀ i < m, NLAPolynomialDegree.readComplex s.memory valuesBase i=values i) :
    ∃ ticks final, execute (program k) ticks s=some final ∧ Halted (program k) final ∧
      ticks≤7*m+10+NLAFFTClientPolynomialInterpolationExecution.interpolationClock k m ∧
      final.indices 3114=2^(Nat.clog 2 m)+1 ∧
      (∀ c < final.indices 3114,
        NLAPolynomialDegree.readComplex final.memory (final.indices 3116) c=
          (NLAPolynomialInterpolationAlgebra.interpolant m (fun j => (j:ℂ)) values).coeff c) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory nodeBase i=(i:ℂ)) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory valuesBase i=values i) ∧
      (∀ z, (z<nodeBase ∨ nodeBase+2*m≤z) →
        (z<B ∨ NLAFFTClientPolynomialInterpolationLayout.endAddress k m B≤z) → final.memory z=s.memory z) ∧
      (∀ i, 4040 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tn,nodes,hen,hat,hpn,hWords,hOutside,hi,hr,htn⟩ :=
    nodeProgram_in_caller []
      (bridge ++ (NLAFFTClientPolynomialInterpolationProgram.rootProgram k).map (relocateInstruction 16 .halt))
      (.copy 0 0 12) m nodeBase s hpc hM hNodeBase
  rw [←program_at_nodes] at hen
  have hpn' : nodes.pc=11 := by simpa using hpn
  have hBridge := bridge_execute k nodes hpn'
  have hIdx : ∀ i, i≠1 → i≠4 → i≠15 → i≠16 →
      (bridged nodes).indices i=nodes.indices i := by
    intro i hi1 hi4 hi15 hi16
    simp only [bridged,Function.update_of_ne hi15,Function.update_of_ne hi16,
      Function.update_of_ne hi4,Function.update_of_ne hi1]
  have hNodeValues : ∀ i < m,
      NLAPolynomialDegree.readComplex (bridged nodes).memory nodeBase i=(i:ℂ) := by
    intro i hiM
    rcases hWords i hiM with ⟨hre,him⟩
    apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,bridged,hre,him]
  have hOldValues : ∀ i < m,
      NLAPolynomialDegree.readComplex (bridged nodes).memory valuesBase i=values i := by
    intro i hiM
    rw [←hValues i hiM]
    dsimp only [bridged,NLAPolynomialDegree.readComplex]
    rw [hOutside (valuesBase+2*i) (Or.inl (by omega)),
      hOutside (valuesBase+2*i+1) (Or.inl (by omega))]
  have hLocalM : (bridged nodes).indices 0=m := by
    rw [hIdx 0 (by decide) (by decide) (by decide) (by decide),hi 0 (by decide) (by decide) (by decide),hM]
  have hLocalSource : (bridged nodes).indices 15=nodeBase := by
    simp [bridged,hi 16 (by decide) (by decide) (by decide),hNodeBase]
  have hLocalValues : (bridged nodes).indices 16=valuesBase := by
    simp [bridged,hi 15 (by decide) (by decide) (by decide),hValuesBase]
  have hLocalB : (bridged nodes).indices 17=B := by
    rw [hIdx 17 (by decide) (by decide) (by decide) (by decide),hi 17 (by decide) (by decide) (by decide),hB]
  obtain ⟨ti,final,hei,hhalt,hpi,hti,hCount,hCoeffs,hDeg,hEval,hNodes,hVals,hMem,hIndices,hReals⟩ :=
    NLAFFTClientPolynomialInterpolationExecution.rootProgram_in_caller nodePrefix [] .halt k m nodeBase valuesBase B hk
      (fun j => (j:ℂ)) values (natural_nodes_distinct m) hBeforeArena (by omega)
      (bridged nodes) (by simpa only [prefix_length] using (show (bridged nodes).pc=16 from rfl))
      hLocalM hLocalSource hLocalValues hLocalB hNodeValues hOldValues
  change execute (program k) ti (bridged nodes)=some final at hei
  have hExec : execute (program k) (tn+5+ti) s=some final := by
    rw [execute_add,execute_add,hen,Option.bind_some,hBridge,Option.bind_some]
    exact hei
  refine ⟨tn+5+ti,final,hExec,hhalt,by omega,hCount,hCoeffs,hNodes,hVals,?_,?_,?_⟩
  · intro z hz hza
    exact (hMem z hza).trans (hOutside z hz)
  · intro i hiI
    rw [hIndices i hiI,hIdx i (by omega) (by omega) (by omega) (by omega)]
    exact hi i (by omega) (by omega) (by omega)
  · intro i hiI
    exact (hReals i hiI).trans (hr i (by omega))

theorem program_in_caller (before after : Program) (stop : Instruction)
    (k m valuesBase nodeBase B : ℕ) (hk : 32≤k)
    (values : ℕ → ℂ) (s : MachineState) (hpc : s.pc=before.length)
    (hM : s.indices 0=m) (hValuesBase : s.indices 15=valuesBase)
    (hNodeBase : s.indices 16=nodeBase) (hB : s.indices 17=B)
    (hBeforeNodes : valuesBase+2*m≤nodeBase) (hBeforeArena : nodeBase+2*m≤B)
    (hValues : ∀ i < m, NLAPolynomialDegree.readComplex s.memory valuesBase i=values i) :
    ∃ ticks final, execute (embedProgram before (program k) after stop) ticks s=some final ∧
      (embedProgram before (program k) after stop)[final.pc]?=some stop ∧
      ticks≤7*m+10+NLAFFTClientPolynomialInterpolationExecution.interpolationClock k m ∧
      final.indices 3114=2^(Nat.clog 2 m)+1 ∧
      (∀ c < final.indices 3114,
        NLAPolynomialDegree.readComplex final.memory (final.indices 3116) c=
          (NLAPolynomialInterpolationAlgebra.interpolant m (fun j => (j:ℂ)) values).coeff c) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory nodeBase i=(i:ℂ)) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory valuesBase i=values i) ∧
      (∀ z, (z<nodeBase ∨ nodeBase+2*m≤z) →
        (z<B ∨ NLAFFTClientPolynomialInterpolationLayout.endAddress k m B≤z) → final.memory z=s.memory z) ∧
      (∀ i, 4040 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,final,he,hh,ht,hCount,hCoeffs,hNodes,hVals,hMem,hIdx,hReals⟩ :=
    program_correct k m valuesBase nodeBase B hk values initial rfl hM hValuesBase
      hNodeBase hB hBeforeNodes hBeforeArena hValues
  have hstart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length final,?_,?_,ht,hCount,hCoeffs,hNodes,hVals,hMem,hIdx,hReals⟩
  · simpa only [hstart] using embedProgram_execute before (program k) after stop ticks initial final he
  · exact embedProgram_halt_target before (program k) after stop final hh

end NLAFFTClientIntegerNodeInterpolation
