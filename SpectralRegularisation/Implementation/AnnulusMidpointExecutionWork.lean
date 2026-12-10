module

/- Full ordinary coefficient-to-annulus query with an actually computed
   midpoint and explicit rational relative margin. All old endpoint data kept. -/
public import SpectralRegularisation.Implementation.AnnulusMidpointProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusMidpointExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAAnnulusQueryProgram NLAAnnulusQuerySetup NLARootRadiusEndpointContract
  NLARootRadiusNumerics NLARootRadiusEndpoints NLAAnnulusInterval NLAAnnulusScanClient
  NLAAnnulusMidpointProgram NLAAnnulusQueryNumerics
open scoped BigOperators

theorem midpointQueryProgram_correct (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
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
    ∃ ticks final k j,execute (midpointQueryProgram radix) ticks initial=some final ∧
      Halted (midpointQueryProgram radix) final ∧ final.pc=(annulusQueryProgram radix).length+3 ∧
      ticks ≤ NLAReadOnlyRadiiSetup.clock radix m B+13*Nat.clog 2 (B+4)+11*m+62 ∧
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
      (∀ i,252 ≤ i → i≠4600 → i≠4601 → final.registers i=initial.registers i) ∧
      final.registers 2=midpoint m j (threshold B) ∧
      0<final.registers 2 ∧ final.registers 2<4*threshold B ∧
      (1-NLAAnnulusQueryNumerics.separationFraction m)*final.registers 2=final.registers 0 ∧
      (1+NLAAnnulusQueryNumerics.separationFraction m)*final.registers 2=final.registers 1 := by
  obtain ⟨roots,hFactor,hOrder,hRoots,ticks,result,k,j,hRun,hHalt,hPc,hClock,hKM,hJK,
      hN,hK,hJ,hLeft,hRight,hCache,hR0,hR1,hCenterResult,hSpec,hMonoL,hMonoU,hLower,hUpper,
      hSplit,hCounted,hZero,hOriginal,hMemory,hIndices,hReals⟩ :=
    NLAAnnulusQueryExecution.annulusQueryProgram_correct radix m B source arena hRadix hm p c
      hMonic hDegree hDisk hCenter hSeparate initial hpc hCount hSource hArena hB hCenterWords hWords
  obtain ⟨final,hTrace,hFinalHalt,hFinalPc,hValue,hMem,hInd,hKeep⟩ :=
    finish_query radix initial result ticks hRun hHalt
  have h0 := hKeep 0 (by decide) (by decide)
  have h1 := hKeep 1 (by decide) (by decide)
  have hMid : final.registers 2=midpoint m j (threshold B) := by
    rw [hValue,hR0,hR1]
    rfl
  have he : 0<threshold B := by unfold threshold;positivity
  have hMidBounds := midpoint_positive_and_lt_four m j hm (hJK.trans hKM) (threshold B) he
  have hMargins := midpoint_margin_identities m j hm (threshold B)
  refine ⟨roots,hFactor,hOrder,hRoots,ticks+4,final,k,j,hTrace,hFinalHalt,hFinalPc,
    by omega,hKM,hJK,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    hMid,?_,?_,?_,?_⟩
  · simpa only [hInd] using hN
  · simpa only [hInd] using hK
  · simpa only [hInd] using hJ
  · simpa only [hInd] using hLeft
  · simpa only [hInd] using hRight
  · exact Cache.transfer m source arena B _ _ hCache (fun i _ => congrFun hInd i)
  · exact h0.trans hR0
  · exact h1.trans hR1
  · rw [hKeep 4600 (by decide) (by decide),hKeep 4601 (by decide) (by decide)]
    exact hCenterResult
  · simpa only [hMem] using hSpec
  · simpa only [hMem] using hMonoL
  · simpa only [hMem] using hMonoU
  · simpa only [hMem] using hLower
  · simpa only [hMem] using hUpper
  · exact hSplit
  · exact hCounted
  · simpa only [hMem] using hZero
  · simpa only [hMem] using hOriginal
  · intro x hx
    exact (congrFun hMem x).trans (hMemory x hx)
  · intro i hi
    exact (congrFun hInd i).trans (hIndices i hi)
  · intro i hi h4600 h4601
    exact (hKeep i (by omega) (by omega)).trans (hReals i hi h4600 h4601)
  · simpa only [hMid] using hMidBounds.1
  · simpa only [hMid] using hMidBounds.2
  · rw [hMid,h0,hR0]
    exact hMargins.1
  · rw [hMid,h1,hR1]
    exact hMargins.2

end NLAAnnulusMidpointExecution
end
