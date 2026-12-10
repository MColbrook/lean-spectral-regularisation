module

/- Arbitrary fetched caller for the entire ordinary-input annulus query. -/
public import SpectralRegularisation.Implementation.AnnulusQueryExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusQueryCaller
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAAnnulusQueryProgram NLAAnnulusQuerySetup NLARootRadiusEndpointContract
  NLARootRadiusNumerics NLARootRadiusEndpoints NLAAnnulusInterval NLAAnnulusScanClient
  NLAAnnulusQueryExecution
open scoped BigOperators

theorem annulusQueryProgram_in_caller (before after : Program) (stop : Instruction) (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=before.length)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩:ℂ)=c)
    (hWords : ∀ i < m+1,readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
    ∃ roots : Fin m → ℂ,p=∏ i,(X-C (roots i)) ∧
      Monotone (fun i => ‖roots i-c‖) ∧ (∀ i,‖roots i‖ ≤ 1) ∧
    ∃ ticks final k j,execute (embedProgram before (annulusQueryProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (annulusQueryProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 8 ∧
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
  let start : MachineState := {initial with pc:=0}
  obtain ⟨roots,hFactor,hOrder,hRoots,ticks,result,k,j,hRun,hHalt,hPc,hClock,hKM,hJK,
      hN,hK,hJ,hLeft,hRight,hCache,hRest⟩ :=
    annulusQueryProgram_correct radix m B source arena hRadix hm p c hMonic hDegree hDisk hCenter
      hSeparate start rfl hCount hSource hArena hB hCenterWords hWords
  have hStart : relocateState before.length start=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (annulusQueryProgram radix) after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨roots,hFactor,hOrder,hRoots,ticks,relocateState before.length result,k,j,hCall,
    embedProgram_halt_target before (annulusQueryProgram radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hKM,hJK,hN,hK,hJ,hLeft,hRight,
    Cache.transfer m source arena B _ _ hCache (fun _ _ => rfl),hRest⟩

end NLAAnnulusQueryCaller
end
