module

/- Proof-only supplementary caller contract for unchanged frozen code. -/
/- Separately versioned count-slot normalization. Reuses ROOT AnnulusUniformTriageCallerWork
static control, proof architecture and mathematical contracts with attribution.
Only the imported triage kernel is replaced by its proved tail-normalized version;
all original ROOT source files stay byte-identical. No duplicate old math credit. -/
/- The complete coefficient-to-circle/cluster/shell program, including
   its internally computed source target counts, in an arbitrary fetched-stop
   caller. No stop execution or uncharged return step is included. -/
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedProgressUniformWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedProgressCaller
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAAnnulusTargetCounts NLAAnnulusTargetCountMachine NLAAnnulusCountNormalizedProgram
  NLAAnnulusCountNormalizedUniformProgram NLAAnnulusCountNormalizedProgressUniform NLAAnnulusCountNormalizedOutcome
  NLARootRadiusEndpointContract NLARootRadiusEndpoints
open scoped BigOperators

theorem uniformProgram_in_caller (before after : Program) (stop : Instruction) (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=before.length)
    (hM : initial.indices 0=m) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
    ∃ roots : Fin m → ℂ, p=∏ i, (X-C (roots i)) ∧
      Monotone (fun i => ‖roots i-c‖) ∧ (∀ i, ‖roots i‖ ≤ 1) ∧
    ∃ ticks final, execute (embedProgram before (uniformProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (uniformProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+(targetProgram.length+(triageProgram radix).length) ∧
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
  let start : MachineState := {initial with pc:=0}
  obtain ⟨roots,hFactor,hOrder,hRoots,ticks,result,hRun,hHalt,hPc,hClock,hG,hH,hLeft,hRight,hCache,hRest⟩ :=
    uniformProgram_correct radix m B source arena hRadix hm p c hMonic hDegree hDisk hCenter
      hSeparate start rfl hM hSource hArena hB hCenterWords hWords
  have hStart : relocateState before.length start=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (uniformProgram radix) after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨roots,hFactor,hOrder,hRoots,ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (uniformProgram radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hG,hH,hLeft,hRight,
    NLAAnnulusQuerySetup.Cache.transfer m source arena B _ _ hCache (fun _ _ => rfl),hRest⟩

end NLAAnnulusCountNormalizedProgressCaller
end
