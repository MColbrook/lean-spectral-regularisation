module

/- Complete original-coefficient-preserving query in an arbitrary caller. -/
public import SpectralRegularisation.Implementation.ReadOnlyRadiiExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReadOnlyRadiiCaller
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAReadOnlyRadiiProgram NLAReadOnlyRadiiSetup NLAReadOnlyRadiiExecution
  NLARootRadiusEndpointContract NLARootRadiusNumerics NLARootRadiusEndpoints
open scoped BigOperators

theorem readOnlyRadiiProgram_in_caller (before after : Program) (stop : Instruction)
    (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (roots : Fin m → ℂ) (c : ℂ) (hFactor : p=∏ i, (X-C (roots i)))
    (hOrder : Monotone (fun i => ‖roots i-c‖)) (hRoots : ∀ i, ‖roots i‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=before.length)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩:ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))
    ∃ ticks final, execute (embedProgram before (readOnlyRadiiProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (readOnlyRadiiProgram radix) after stop)[final.pc]?=some stop ∧ final.pc=before.length+address radix 5 ∧
      final.indices 0=m+1 ∧ final.indices 15=source ∧ final.indices 17=arena ∧ final.indices 197=B ∧
      (⟨final.registers 0,final.registers 1⟩:ℂ)=c ∧
      (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
      final.indices 3518=out.leftBase ∧ final.indices 3519=out.rightBase ∧ final.indices 3520=out.workBase ∧
      (∀ i < NLARootZeroSplit.zeroCount (fun j => roots j-c), final.memory (out.leftBase+i)=0 ∧
        final.memory (out.rightBase+i)=(1+relativeRadiusError m)*threshold B) ∧
      (∀ i : Fin m, EndpointSpec m B ‖roots i-c‖
        (final.memory (out.leftBase+i.val)) (final.memory (out.rightBase+i.val))) ∧
      Monotone (fun i : Fin m => final.memory (out.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (out.rightBase+i.val)) ∧
      (∃ cut ≤ m,
        (∀ i < cut, final.memory (out.leftBase+i)=0 ∧
          final.memory (out.rightBase+i)=(1+relativeRadiusError m)*threshold B) ∧
        (∀ i, cut ≤ i → i < m → 0 < final.memory (out.leftBase+i) ∧
          final.memory (out.rightBase+i)/final.memory (out.leftBase+i) ≤ 1+4*relativeRadiusError m)) ∧
      (∀ x, x < arena ∨ workspaceEnd radix m B arena ≤ x → final.memory x=initial.memory x) ∧
      (∀ r, 4210 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 252 ≤ r → final.registers r=initial.registers r) ∧ ticks ≤ clock radix m B  := by
  let start : MachineState := {initial with pc:=0}
  obtain ⟨ticks,result,he,hh,hp,h0,h15,h17,h197,hc,hInput,hL,hU,hW,hZero,hSpec,hML,hMU,hCut,hMem,hIdx,hReal,hTime⟩ :=
    readOnlyRadiiProgram_correct radix m B source arena hRadix hm p roots c hFactor hOrder hRoots hCenter
      hSeparate start rfl hCount hSource hArena hB hCenterWords hWords
  have hStart : relocateState before.length start=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (readOnlyRadiiProgram radix) after stop ticks start result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before (readOnlyRadiiProgram radix) after stop result hh,
    by change before.length+result.pc=_;rw [hp],h0,h15,h17,h197,hc,hInput,hL,hU,hW,hZero,hSpec,hML,hMU,hCut,hMem,hIdx,hReal,hTime⟩

end NLAReadOnlyRadiiCaller
end
