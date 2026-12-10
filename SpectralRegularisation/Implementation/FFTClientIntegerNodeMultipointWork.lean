module

/- Attributed source port of IntegerNodeMultipointWork; original pinned source SHA256 ddc8978a42837d7e772c80abbbb99c12a113c2cae9c57587d5aeebc22ddcde10. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.IntegerNodeTableWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork

@[expose] public section

/-! Ordinary polynomial coefficients to values at computed rational nodes.
The program constructs every point j+0i and invokes the actual multipoint
client. No point/evaluation table or point-oracle input is assumed. -/
noncomputable section
namespace NLAFFTClientIntegerNodeMultipoint
open DeterministicSpectralRegularisation NLAIntegerNodeTable

def setupCode : Program := [
  .indexLiteral 2 0 1,
  .indexAdd 4 0 2 2,
  .indexAdd 0 1 2 3]

def afterNodes : Program := [
  .indexLiteral 2 0 16,
  .indexAdd 1 0 2 17,
  .indexAdd 0 4 2 18]

def mpPrefix : Program := setupCode ++
  nodeProgram.map (relocateInstruction 3 (.copy 0 0 15)) ++ afterNodes

def program (k : ℕ) : Program :=
  embedProgram mpPrefix (NLAFFTClientPolynomialMultipointProgram.rootProgram k) [] .halt

theorem prefix_length : mpPrefix.length=18 := by
  simp [mpPrefix,setupCode,afterNodes,nodeProgram_length]

theorem program_at_nodes (k : ℕ) :
    program k=embedProgram setupCode nodeProgram
      (afterNodes ++ (NLAFFTClientPolynomialMultipointProgram.rootProgram k).map
        (relocateInstruction 18 .halt)) (.copy 0 0 15) := by
  simp only [program,embedProgram,prefix_length,List.append_nil]
  simp only [mpPrefix,setupCode,List.length_cons,List.length_nil,List.append_assoc]

def prepared (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update (Function.update (Function.update s.indices 2 0)
      4 (s.indices 0)) 0 (s.indices 1)}

theorem setup_execute (k : ℕ) (s : MachineState) (hpc : s.pc=0) :
    execute (program k) 3 s=some (prepared s) := by
  simp [execute,step,program,embedProgram,mpPrefix,setupCode,afterNodes,nodeProgram,hpc,
    prepared,relocateInstruction]

def bridged (s : MachineState) : MachineState :=
  {s with
    pc := 18
    indices := Function.update (Function.update (Function.update s.indices 2 0)
      1 (s.indices 0)) 0 (s.indices 4)}

theorem bridge_execute (k : ℕ) (s : MachineState) (hpc : s.pc=14) :
    execute (program k) 4 s=some (bridged s) := by
  simp [execute,step,program,embedProgram,mpPrefix,setupCode,afterNodes,nodeProgram,hpc,
    bridged,relocateInstruction]

def endAddress (k N m B : ℕ) : ℕ :=
  NLAFFTClientPolynomialMultipointLayout.workspaceEnd k
    (NLAFFTClientPolynomialMultipointLayout.workspace
      (NLAFFTClientPolynomialMultipointLayout.treeEnd B (67*k+4) (Nat.clog 2 m))
      (2^(Nat.clog 2 m)) (Nat.clog 2 m)) N (2^(Nat.clog 2 m))

theorem program_correct (k N m coeffBase nodeBase B : ℕ) (hk : 32≤k)
    (p : Polynomial ℂ) (hp : p.degree<(N : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=0) (hN : s.indices 0=N) (hM : s.indices 1=m)
    (hCoeffBase : s.indices 15=coeffBase) (hNodeBase : s.indices 16=nodeBase) (hB : s.indices 17=B)
    (hBeforeNodes : coeffBase+2*N≤nodeBase) (hBeforeArena : nodeBase+2*m≤B)
    (hCoeffs : ∀ i < N, NLAPolynomialDegree.readComplex s.memory coeffBase i=p.coeff i) :
    ∃ ticks final, execute (program k) ticks s=some final ∧ Halted (program k) final ∧
      ticks≤7*m+12+NLAFFTClientPolynomialMultipointExecution.multipointClock k N m ∧
      m≤final.indices 2605 ∧ B≤final.indices 2636 ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory (final.indices 2636) i=p.eval (i:ℂ)) ∧
      (∀ i < N, NLAPolynomialDegree.readComplex final.memory coeffBase i=p.coeff i) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory nodeBase i=(i:ℂ)) ∧
      (∀ z, (z<nodeBase ∨ nodeBase+2*m≤z) →
        (z<B ∨ endAddress k N m B≤z) → final.memory z=s.memory z) ∧
      (∀ i, 2700 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  have hSetup := setup_execute k s hpc
  obtain ⟨tn,nodes,hen,hat,hpn,hWords,hOutside,hi,hr,htn⟩ :=
    nodeProgram_in_caller setupCode
      (afterNodes ++ (NLAFFTClientPolynomialMultipointProgram.rootProgram k).map (relocateInstruction 18 .halt))
      (.copy 0 0 15) m nodeBase (prepared s) (by simp [setupCode,prepared])
      (by simp [prepared,hM]) (by simp [prepared,hNodeBase])
  rw [←program_at_nodes] at hen
  have hpn' : nodes.pc=14 := by simpa [setupCode] using hpn
  have hBridge := bridge_execute k nodes hpn'
  have hIdx : ∀ i, i≠0 → i≠1 → i≠2 →
      (bridged nodes).indices i=nodes.indices i := by
    intro i hi0 hi1 hi2
    simp only [bridged,Function.update_of_ne hi0,Function.update_of_ne hi1,Function.update_of_ne hi2]
  have hNodeValues : ∀ i < m,
      NLAPolynomialDegree.readComplex (bridged nodes).memory nodeBase i=(i:ℂ) := by
    intro i hiM
    rcases hWords i hiM with ⟨hre,him⟩
    apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,bridged,hre,him]
  have hOldCoeffs : ∀ i < N,
      NLAPolynomialDegree.readComplex (bridged nodes).memory coeffBase i=p.coeff i := by
    intro i hiN
    rw [←hCoeffs i hiN]
    dsimp only [bridged,prepared,NLAPolynomialDegree.readComplex]
    rw [hOutside (coeffBase+2*i) (Or.inl (by omega)),
      hOutside (coeffBase+2*i+1) (Or.inl (by omega))]
    rfl
  have hLocalN : (bridged nodes).indices 0=N := by
    simp [bridged,hi 4 (by decide) (by decide) (by decide),prepared,hN]
  have hLocalM : (bridged nodes).indices 1=m := by
    simp [bridged,hi 0 (by decide) (by decide) (by decide),prepared,hM]
  have hLocalCoeff : (bridged nodes).indices 15=coeffBase := by
    rw [hIdx 15 (by decide) (by decide) (by decide),hi 15 (by decide) (by decide) (by decide)]
    simpa [prepared] using hCoeffBase
  have hLocalNode : (bridged nodes).indices 16=nodeBase := by
    rw [hIdx 16 (by decide) (by decide) (by decide),hi 16 (by decide) (by decide) (by decide)]
    simpa [prepared] using hNodeBase
  have hLocalB : (bridged nodes).indices 17=B := by
    rw [hIdx 17 (by decide) (by decide) (by decide),hi 17 (by decide) (by decide) (by decide)]
    simpa [prepared] using hB
  obtain ⟨tm,final,hem,hhalt,hpm,htm,hCount,hPad,hDepth,hRemPad,hOne,hPtr,hEvals,hKeep,hNodes,hMem,hIndices,hReals⟩ :=
    NLAFFTClientPolynomialMultipoint.multipointProgram_in_caller mpPrefix [] .halt k N m coeffBase nodeBase B hk p
      (fun j => (j:ℂ)) hp (by omega) hBeforeArena (bridged nodes)
      (by simpa only [prefix_length] using (show (bridged nodes).pc=18 from rfl))
      hLocalN hLocalM hLocalCoeff hLocalNode hLocalB hOldCoeffs hNodeValues
  change execute (program k) tm (bridged nodes)=some final at hem
  have hOutputLower : B≤final.indices 2636 := by
    rw [hPtr]
    dsimp only [NLAFFTClientPolynomialMultipointLayout.remainderBase,
      NLAFFTClientPolynomialMultipointLayout.treeEnd,NLAPolynomialProductTreeLayout.levelBase]
    omega
  have hExec : execute (program k) (3+tn+4+tm) s=some final := by
    rw [execute_add,execute_add,execute_add,hSetup,Option.bind_some,hen,Option.bind_some,hBridge,Option.bind_some]
    exact hem
  refine ⟨3+tn+4+tm,final,hExec,hhalt,by omega,hCount,hOutputLower,hEvals,hKeep,hNodes,?_,?_,?_⟩
  · intro z hz hza
    exact (hMem z hza).trans (hOutside z hz)
  · intro i hiI
    rw [hIndices i hiI,hIdx i (by omega) (by omega) (by omega),hi i (by omega) (by omega) (by omega)]
    simp only [prepared,Function.update_of_ne (by omega : i≠0),
      Function.update_of_ne (by omega : i≠4),Function.update_of_ne (by omega : i≠2)]
  · intro i hiI
    exact (hReals i hiI).trans (hr i (by omega))

theorem program_in_caller (before after : Program) (stop : Instruction)
    (k N m coeffBase nodeBase B : ℕ) (hk : 32≤k)
    (p : Polynomial ℂ) (hp : p.degree<(N : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=before.length) (hN : s.indices 0=N) (hM : s.indices 1=m)
    (hCoeffBase : s.indices 15=coeffBase) (hNodeBase : s.indices 16=nodeBase) (hB : s.indices 17=B)
    (hBeforeNodes : coeffBase+2*N≤nodeBase) (hBeforeArena : nodeBase+2*m≤B)
    (hCoeffs : ∀ i < N, NLAPolynomialDegree.readComplex s.memory coeffBase i=p.coeff i) :
    ∃ ticks final, execute (embedProgram before (program k) after stop) ticks s=some final ∧
      (embedProgram before (program k) after stop)[final.pc]?=some stop ∧
      ticks≤7*m+12+NLAFFTClientPolynomialMultipointExecution.multipointClock k N m ∧
      m≤final.indices 2605 ∧ B≤final.indices 2636 ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory (final.indices 2636) i=p.eval (i:ℂ)) ∧
      (∀ i < N, NLAPolynomialDegree.readComplex final.memory coeffBase i=p.coeff i) ∧
      (∀ i < m, NLAPolynomialDegree.readComplex final.memory nodeBase i=(i:ℂ)) ∧
      (∀ z, (z<nodeBase ∨ nodeBase+2*m≤z) →
        (z<B ∨ endAddress k N m B≤z) → final.memory z=s.memory z) ∧
      (∀ i, 2700 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,final,he,hh,ht,hCount,hOutputLower,hEvals,hKeep,hNodes,hMem,hIdx,hReals⟩ :=
    program_correct k N m coeffBase nodeBase B hk p hp initial rfl hN hM hCoeffBase
      hNodeBase hB hBeforeNodes hBeforeArena hCoeffs
  have hstart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length final,?_,?_,ht,hCount,hOutputLower,hEvals,hKeep,hNodes,hMem,hIdx,hReals⟩
  · simpa only [hstart] using embedProgram_execute before (program k) after stop ticks initial final he
  · exact embedProgram_halt_target before (program k) after stop final hh

end NLAFFTClientIntegerNodeMultipoint
