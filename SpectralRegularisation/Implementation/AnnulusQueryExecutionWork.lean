module

/- Genuine raw-polynomial coefficient query followed by its charged empty-annulus scan.
   The result counts multiplicities through a derived ordered factorization. -/
public import SpectralRegularisation.Implementation.AnnulusQueryPrefixExecutionWork
public import SpectralRegularisation.Implementation.AnnulusScanClientWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusQueryExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAAnnulusQueryProgram NLAAnnulusQuerySetup NLARootRadiusEndpointContract
  NLARootRadiusNumerics NLARootRadiusEndpoints NLAAnnulusInterval NLAAnnulusScanClient
open scoped BigOperators

theorem annulusQueryProgram_correct (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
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
    ∃ ticks final k j,execute (annulusQueryProgram radix) ticks initial=some final ∧
      Halted (annulusQueryProgram radix) final ∧ final.pc=address radix 8 ∧
      ticks ≤ NLAReadOnlyRadiiSetup.clock radix m B+13*Nat.clog 2 (B+4)+11*m+58 ∧
      k ≤ m ∧ j ≤ k ∧ final.indices 0=m ∧ final.indices 1=k ∧ final.indices 4=j ∧
      final.indices 15=out.leftBase ∧ final.indices 16=out.rightBase ∧
      Cache m source arena B out.leftBase out.rightBase final ∧
      final.registers 0=inner m j (threshold B) ∧ final.registers 1=outer m j (threshold B) ∧
      (⟨final.registers 4600,final.registers 4601⟩:ℂ)=c ∧
      (∀ i : Fin m,EndpointSpec m B ‖roots i-c‖
        (final.memory (out.leftBase+i.val)) (final.memory (out.rightBase+i.val))) ∧
      Monotone (fun i : Fin m => final.memory (out.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (out.rightBase+i.val)) ∧
      (∀ i : Fin m,i.val<k → final.memory (out.rightBase+i.val) < inner m j (threshold B)) ∧
      (∀ i : Fin m,k ≤ i.val → outer m j (threshold B) < final.memory (out.leftBase+i.val)) ∧
      (∀ i : Fin m,‖roots i-c‖<midpoint m j (threshold B) ↔ i.val<k) ∧
      Nonempty ({i : Fin m // ‖roots i-c‖<midpoint m j (threshold B)} ≃ Fin k) ∧
      (∀ cut ≤ m,(∀ i : Fin m,i.val<cut → final.memory (out.leftBase+i.val)=0) → cut ≤ k) ∧
      (∀ i < m+1,readComplex final.memory source i=p.coeff i) ∧
      (∀ x,x<arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,(4210 ≤ i ∧ i<4600) ∨ 4620 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,252 ≤ i → i≠4600 → i≠4601 → final.registers i=initial.registers i) := by
  let out := NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
  obtain ⟨roots,hFactor,hOrder,hRoots,tp,ready,hPrefix,hPc,hClock,hN,hLeft,hRight,hCache,hEta,hPsi,
      hC,hOriginal,hSpec,hMonoL,hMonoU,hZero,hMemory,hIndices,hReals⟩ :=
    NLAAnnulusQueryPrefixExecution.prefix_correct radix m B source arena hRadix hm p c hMonic hDegree
      hDisk hCenter hSeparate initial hpc hCount hSource hArena hB hCenterWords hWords
  let L : Fin m → ℝ := fun i => ready.memory (out.leftBase+i.val)
  let U : Fin m → ℝ := fun i => ready.memory (out.rightBase+i.val)
  have hWidth : ∀ i,U i ≤ (1+relativeRadiusError m)*threshold B ∨
      U i ≤ (1+4*relativeRadiusError m)*L i := by
    intro i
    rcases (hSpec i).2.2.1 with ⟨hZero,hTiny⟩|⟨hPositive,hRelative⟩
    · exact Or.inl hTiny.le
    · exact Or.inr ((div_le_iff₀ hPositive).mp hRelative)
  have hPositive : 0<threshold B := by unfold threshold;positivity
  obtain ⟨ts,result,k,j,hScan,hScanHalt,hScanClock,hComplete⟩ :=
    NLAAnnulusScanRoot.scanProgram_correct m out.leftBase out.rightBase hm (threshold B) hPositive
      L U hMonoL hWidth {ready with pc:=0} rfl hN hLeft hRight hEta hPsi (fun _ => rfl) (fun _ => rfl)
  let final := returned radix 7 result
  have heScan : execute (annulusQueryProgram radix) (ts+1) ready=some final :=
    execute_call radix 7 NLAAnnulusScanMachine.scanProgram (by decide) rfl ready result hPc ts hScan hScanHalt
  have hFull : execute (annulusQueryProgram radix) (tp+(ts+1)) initial=some final := by
    rw [execute_add,hPrefix,Option.bind_some]
    exact heScan
  have hFinalMemory : final.memory=ready.memory := hComplete.memory
  have hLower : ∀ i,L i ≤ ‖roots i-c‖ := fun i => (hSpec i).1
  have hUpper : ∀ i,‖roots i-c‖ ≤ U i := fun i => (hSpec i).2.1
  have hSplit := enclosed_distance_split m out.leftBase out.rightBase k j hm (threshold B) hPositive
    L U (fun i => ‖roots i-c‖) {ready with pc:=0} result hComplete hLower hUpper
  have hCounted := enclosed_distance_count m out.leftBase out.rightBase k j hm (threshold B) hPositive
    L U (fun i => ‖roots i-c‖) {ready with pc:=0} result hComplete hLower hUpper
  refine ⟨roots,hFactor,hOrder,hRoots,_,final,k,j,hFull,program_halted radix final rfl,rfl,by omega,
    hComplete.countBound,hComplete.annulusBound,hComplete.count,hComplete.cursor,hComplete.annulus,
    hComplete.leftBase,hComplete.rightBase,?_,hComplete.innerRadius,hComplete.outerRadius,?_,?_,?_,?_,?_,?_,
    hSplit,hCounted,?_,?_,?_,?_,?_⟩
  · exact Cache.transfer m source arena B out.leftBase out.rightBase hCache (by
      intro i hi
      exact hComplete.indices i (by omega))
  · change (⟨result.registers 4600,result.registers 4601⟩:ℂ)=c
    rw [hComplete.registers 4600 (by decide),hComplete.registers 4601 (by decide)]
    exact hC
  · simpa only [hFinalMemory] using hSpec
  · simpa only [hFinalMemory] using hMonoL
  · simpa only [hFinalMemory] using hMonoU
  · intro i hi
    rw [hFinalMemory]
    exact hComplete.before i hi
  · intro i hi
    rw [hFinalMemory]
    exact hComplete.after i hi
  · intro cut hCut hZero
    apply zero_prefix_le_count m out.leftBase out.rightBase k j cut hm (threshold B) hPositive
      L U {ready with pc:=0} result hComplete hCut
    intro i hi
    simpa only [hFinalMemory] using hZero i hi
  · simpa only [hFinalMemory] using hOriginal
  · intro x hx
    rw [hFinalMemory]
    exact hMemory x hx
  · intro i hi
    exact (hComplete.indices i (by omega)).trans (hIndices i hi)
  · intro i hi hn0 hn1
    exact (hComplete.registers i (by omega)).trans (hReals i hi hn0 hn1)

end NLAAnnulusQueryExecution
end
