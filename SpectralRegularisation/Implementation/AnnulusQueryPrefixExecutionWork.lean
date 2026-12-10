module

/- Raw polynomial words to a fully prepared actual annulus-scan entry.
   All radius arrays and both scalar parameters are computed, not supplied. -/
public import SpectralRegularisation.Implementation.AnnulusQuerySetupWork
public import SpectralRegularisation.Implementation.ReadOnlyRadiiInputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace NLAAnnulusQueryPrefixExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAAnnulusQueryProgram NLAAnnulusQuerySetup NLARootRadiusEndpointContract
  NLARootRadiusNumerics NLARootRadiusEndpoints
open scoped BigOperators

theorem prefix_correct (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=0)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩:ℂ)=c)
    (hWords : ∀ i < m+1,readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
    ∃ roots : Fin m → ℂ,p=∏ i,(X-C (roots i)) ∧
      Monotone (fun i => ‖roots i-c‖) ∧ (∀ i,‖roots i‖ ≤ 1) ∧
    ∃ ticks final,execute (annulusQueryProgram radix) ticks initial=some final ∧
      final.pc=address radix 7 ∧
      ticks ≤ NLAReadOnlyRadiiSetup.clock radix m B+13*Nat.clog 2 (B+4)+41 ∧
      final.indices 0=m ∧ final.indices 15=out.leftBase ∧ final.indices 16=out.rightBase ∧
      Cache m source arena B out.leftBase out.rightBase final ∧
      final.registers 0=threshold B ∧ final.registers 5=NLAAnnulusNumerics.psi m ∧
      (⟨final.registers 4600,final.registers 4601⟩:ℂ)=c ∧
      (∀ i < m+1,readComplex final.memory source i=p.coeff i) ∧
      (∀ i : Fin m,EndpointSpec m B ‖roots i-c‖
        (final.memory (out.leftBase+i.val)) (final.memory (out.rightBase+i.val))) ∧
      Monotone (fun i : Fin m => final.memory (out.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (out.rightBase+i.val)) ∧
      (∀ i < NLARootZeroSplit.zeroCount (fun j => roots j-c),final.memory (out.leftBase+i)=0 ∧
        final.memory (out.rightBase+i)=(1+relativeRadiusError m)*threshold B) ∧
      (∀ x,x<arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,(4210 ≤ i ∧ i<4600) ∨ 4620 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,252 ≤ i → i≠4600 → i≠4601 → final.registers i=initial.registers i) := by
  let out := NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
  obtain ⟨roots,hFactor,hOrder,hRoots,tq,query,hQRun,hQHalt,hQPc,hQN,hQSource,hQArena,hQB,hQC,
      hQWords,hQLeft,hQRight,hQWork,hQZero,hQSpec,hQMonoL,hQMonoU,hQCut,hQMemory,hQIndices,hQReals,hQClock⟩ :=
    NLAReadOnlyRadiiInput.readOnlyRadiiProgram_from_polynomial radix m B source arena hRadix hm p c
      hMonic hDegree hDisk hCenter hSeparate {initial with pc:=0} rfl hCount hSource hArena hB hCenterWords hWords
  let queried := returned radix 0 query
  have heQ : execute (annulusQueryProgram radix) (tq+1) initial=some queried :=
    execute_call radix 0 (NLAReadOnlyRadiiProgram.readOnlyRadiiProgram radix) (by decide) rfl initial query
      (by simpa [address] using hpc) tq hQRun hQHalt
  let args := prepared radix 1 startAssignments queried
  have heA : execute (annulusQueryProgram radix) 11 queried=some args :=
    setup_call radix 1 startAssignments (by decide) rfl queried rfl
  have hCache : Cache m source arena B out.leftBase out.rightBase args :=
    start_values radix m source arena B out.leftBase out.rightBase queried hQN hQSource hQArena hQB hQLeft hQRight
  have heInput : execute (annulusQueryProgram radix) 5 args=some (powerReady radix args) :=
    power_input_call radix args rfl
  have hInput : (powerReady radix args).registers 0=((B+3:ℕ):ℝ) := by
    simp [powerReady,hCache.powerExponent]
  obtain ⟨tp,power,hPowerRun,hPowerHalt,hPowerPc,hPowerClock,hPowerValue,hPowerQ,hPowerZero,
      hPowerRealZero,hPowerOne,hPowerMemory,hPowerIndices,hPowerReals⟩ :=
    NLAScalarIntegerPower.powerProgram_correct (B+3) {powerReady radix args with pc:=0} rfl hInput
  rw [show B+3+1=B+4 by omega] at hPowerClock
  let powered := returned radix 3 power
  have hePower : execute (annulusQueryProgram radix) (tp+1) (powerReady radix args)=some powered :=
    execute_call radix 3 NLAScalarIntegerPower.powerProgram (by decide) rfl (powerReady radix args) power rfl tp hPowerRun hPowerHalt
  have hEta : powered.registers 4=threshold B := by
    simpa [powered,returned,powerReady,threshold] using hPowerValue
  have hCacheP : Cache m source arena B out.leftBase out.rightBase powered :=
    Cache.transfer m source arena B out.leftBase out.rightBase hCache (by
      intro i hi
      exact hPowerIndices i (by omega))
  let scanArgs := prepared radix 4 scanAssignments powered
  have heScanArgs : execute (annulusQueryProgram radix) 4 powered=some scanArgs :=
    setup_call radix 4 scanAssignments (by decide) rfl powered rfl
  obtain ⟨hScanN,hScanLeft,hScanRight,hScanCache⟩ :=
    scan_values radix m source arena B out.leftBase out.rightBase powered hCacheP
  have heEta : execute (annulusQueryProgram radix) 2 scanArgs=some (etaReady radix scanArgs) :=
    eta_call radix scanArgs rfl
  have hEtaReady : (etaReady radix scanArgs).registers 0=threshold B := by
    change scanArgs.registers 4=threshold B
    rw [prepared_registers]
    exact hEta
  obtain ⟨psi,hPsiRun,hPsiHalt,hPsiPc,hPsiValue,hPsiMemory,hPsiIndices,hPsiReals⟩ :=
    NLAAnnulusPsiMachine.psiProgram_correct m (by omega) {etaReady radix scanArgs with pc:=0} rfl hScanN
  let final := returned radix 6 psi
  have hePsi : execute (annulusQueryProgram radix) 7 (etaReady radix scanArgs)=some final :=
    execute_call radix 6 NLAAnnulusPsiMachine.psiProgram (by decide) rfl (etaReady radix scanArgs) psi rfl 6 hPsiRun hPsiHalt
  have hFinalMemory : final.memory=query.memory :=
    hPsiMemory.trans ((prepared_memory radix 4 scanAssignments powered).trans
      (hPowerMemory.trans (prepared_memory radix 1 startAssignments queried)))
  have hFinalPowerReals (i : ℕ) (hi : 252 ≤ i) : final.registers i=powered.registers i := by
    have hPsi := hPsiReals i (by omega) (by omega) (by omega)
    exact hPsi.trans (by
      change (Function.update scanArgs.registers 0 (scanArgs.registers 4)) i=powered.registers i
      rw [Function.update_of_ne (by omega : i≠0)]
      exact congrFun (prepared_registers radix 4 scanAssignments powered) i)
  have hSavedCenter : (⟨(powerReady radix args).registers 4600,(powerReady radix args).registers 4601⟩:ℂ)=c := by
    have hArgsCenter : (⟨args.registers 0,args.registers 1⟩:ℂ)=c := by
      rw [prepared_registers]
      exact hQC
    simpa [powerReady] using hArgsCenter
  have hCenterFinal : (⟨final.registers 4600,final.registers 4601⟩:ℂ)=c := by
    rw [hFinalPowerReals 4600 (by decide),hFinalPowerReals 4601 (by decide)]
    change (⟨power.registers 4600,power.registers 4601⟩:ℂ)=c
    rw [hPowerReals 4600 (by decide),hPowerReals 4601 (by decide)]
    exact hSavedCenter
  have hTrace : execute (annulusQueryProgram radix) ((tq+1)+11+5+(tp+1)+4+2+7) initial=some final := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,
      heQ,Option.bind_some,heA,Option.bind_some,heInput,Option.bind_some,
      hePower,Option.bind_some,heScanArgs,Option.bind_some,heEta,Option.bind_some,hePsi]
  refine ⟨roots,hFactor,hOrder,hRoots,_,final,hTrace,rfl,by omega,
    (congrFun hPsiIndices 0).trans hScanN,(congrFun hPsiIndices 15).trans hScanLeft,
    (congrFun hPsiIndices 16).trans hScanRight,?_,?_,hPsiValue,hCenterFinal,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Cache.transfer m source arena B out.leftBase out.rightBase hScanCache (by
      intro i hi
      exact congrFun hPsiIndices i)
  · exact (hPsiReals 0 (by decide) (by decide) (by decide)).trans hEtaReady
  · simpa only [hFinalMemory] using hQWords
  · simpa only [hFinalMemory] using hQSpec
  · simpa only [hFinalMemory] using hQMonoL
  · simpa only [hFinalMemory] using hQMonoU
  · simpa only [hFinalMemory] using hQZero
  · intro x hx
    rw [hFinalMemory]
    exact hQMemory x hx
  · intro i hi
    have hLower : 4210 ≤ i := by omega
    have hArg : args.indices i=queried.indices i := by
      apply prepared_index
      simp [startAssignments,NLANaturalIndexCode.destination]
      omega
    have hScanArg : scanArgs.indices i=powered.indices i := by
      apply prepared_index
      simp [scanAssignments,NLANaturalIndexCode.destination]
      omega
    exact (congrFun hPsiIndices i).trans (hScanArg.trans
      ((hPowerIndices i (by omega)).trans (hArg.trans (hQIndices i hLower))))
  · intro i hi hn0 hn1
    exact (hFinalPowerReals i hi).trans ((hPowerReals i (by omega)).trans
      (((powerReady_frames radix args).2.2 i hi hn0 hn1).trans
        ((congrFun (prepared_registers radix 1 startAssignments queried) i).trans (hQReals i hi))))

end NLAAnnulusQueryPrefixExecution
end
