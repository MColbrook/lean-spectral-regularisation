module

/- No root enumeration, factorization or ordering is supplied to this
   endpoint: they follow from monicity, degree and the unit-disk root domain.
   The ghost roots below never enter the ordinary RAM initial state. -/
public import SpectralRegularisation.Implementation.RootDistanceOrderWork
public import SpectralRegularisation.Implementation.TranslatedRadiiCallerWork

@[expose] public section

noncomputable section
namespace NLATranslatedRadiiInput
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLATranslatedRadiiProgram NLATranslatedRadiiSetup
open NLARootRadiusEndpointContract NLARootRadiusNumerics NLARootRadiusEndpoints
open scoped BigOperators

theorem translatedRadiiProgram_from_polynomial (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=0)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩:ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B arena
    ∃ roots : Fin m → ℂ, p=∏ i, (X-C (roots i)) ∧
      Monotone (fun i => ‖roots i-c‖) ∧ (∀ i, ‖roots i‖ ≤ 1) ∧
    ∃ ticks final, execute (translatedRadiiProgram radix) ticks initial=some final ∧
      Halted (translatedRadiiProgram radix) final ∧ final.pc=address radix 4 ∧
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
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ workspaceEnd radix m B arena ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 4002 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 235 ≤ r → final.registers r=initial.registers r) ∧ ticks ≤ clock radix m B  := by
  obtain ⟨roots,hFactor,hOrder,hRoots⟩ :=
    NLARootDistanceOrder.exists_ordered_unit_disk_factorization p c hMonic hDegree hDisk
  exact ⟨roots,hFactor,hOrder,hRoots,
    NLATranslatedRadiiExecution.translatedRadiiProgram_correct radix m B source arena hRadix hm p roots c hFactor hOrder hRoots hCenter
      hSeparate initial hpc hCount hSource hArena hB hCenterWords hWords⟩

theorem translatedRadiiProgram_from_polynomial_in_caller (before after : Program) (stop : Instruction)
    (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hCenter : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=before.length)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCenterWords : (⟨initial.registers 0,initial.registers 1⟩:ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    let out := NLAPolynomialRadiiExecution.outputLayout radix m B arena
    ∃ roots : Fin m → ℂ, p=∏ i, (X-C (roots i)) ∧
      Monotone (fun i => ‖roots i-c‖) ∧ (∀ i, ‖roots i‖ ≤ 1) ∧
    ∃ ticks final, execute (embedProgram before (translatedRadiiProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (translatedRadiiProgram radix) after stop)[final.pc]?=some stop ∧ final.pc=before.length+address radix 4 ∧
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
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ workspaceEnd radix m B arena ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 4002 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 235 ≤ r → final.registers r=initial.registers r) ∧ ticks ≤ clock radix m B   := by
  obtain ⟨roots,hFactor,hOrder,hRoots⟩ :=
    NLARootDistanceOrder.exists_ordered_unit_disk_factorization p c hMonic hDegree hDisk
  exact ⟨roots,hFactor,hOrder,hRoots,
    NLATranslatedRadiiCaller.translatedRadiiProgram_in_caller before after stop radix m B source arena hRadix hm p roots c hFactor hOrder hRoots hCenter
      hSeparate initial hpc hCount hSource hArena hB hCenterWords hWords⟩

end NLATranslatedRadiiInput
end
