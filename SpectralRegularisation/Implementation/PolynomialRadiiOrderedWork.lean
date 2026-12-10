module

/- Full ordered-root endpoint contract from original monic coefficient words.
   Rank fidelity is derived from the ghost ordered root list, not supplied as
   an edge/root matching or an input to the ordinary RAM program. -/
public import SpectralRegularisation.Implementation.PolynomialRadiiExecutionWork
public import SpectralRegularisation.Implementation.RootZeroRankWork

@[expose] public section

noncomputable section
namespace NLAPolynomialRadiiOrdered
open Polynomial DeterministicSpectralRegularisation NLAPolynomialRadiiProgram
open NLAPolynomialRadiiExecution NLARootZeroSplit NLARootRadiusEndpointContract
open NLARootRadiusNumerics NLARootRadiusEndpoints
open scoped BigOperators

theorem radiiProgram_ordered_correct (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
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
        final.memory (c.rightBase+i)=(1+relativeRadiusError m)*threshold B) ∧
      (∀ i : Fin m, EndpointSpec m B ‖roots i‖
        (final.memory (c.leftBase+i.val)) (final.memory (c.rightBase+i.val))) ∧
      Monotone (fun i : Fin m => final.memory (c.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (c.rightBase+i.val)) ∧
      (∃ cut ≤ m,
        (∀ i < cut, final.memory (c.leftBase+i)=0 ∧
          final.memory (c.rightBase+i)=(1+relativeRadiusError m)*threshold B) ∧
        (∀ i, cut ≤ i → i < m → 0 < final.memory (c.leftBase+i) ∧
          final.memory (c.rightBase+i)/final.memory (c.leftBase+i) ≤ 1+4*relativeRadiusError m)) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ c.workBase+Nat.clog 2 (B+9)+1 ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 3521 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 235 ≤ r → final.registers r=initial.registers r) ∧ steps ≤ clock radix m B := by
  obtain ⟨steps,final,he,hh,hpcF,hL,hU,hW,hZero,hSpec,hMonoL,hMonoU,hCut,hMem,hIdx,hReal,hClock⟩ :=
    radiiProgram_correct radix m B source arena hRadix hm p roots hFactor hOrder hCap
      hSeparate initial hpc hCount hSource hArena hB hWords
  refine ⟨steps,final,he,hh,hpcF,hL,hU,hW,hZero,?_,hMonoL,hMonoU,hCut,hMem,hIdx,hReal,hClock⟩
  intro i
  have h := hSpec i.val i.isLt
  rwa [NLARootZeroRank.joinedRadius_eq_ordered_norm roots hOrder i] at h

theorem radiiProgram_ordered_in_caller (before after : Program) (stop : Instruction)
    (radix m B source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (roots : Fin m → ℂ) (hFactor : p=∏ i, (X-C (roots i)))
    (hOrder : Monotone (fun i => ‖roots i‖)) (hCap : ∀ i, ‖roots i‖ ≤ 17)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState) (hpc : initial.pc=before.length)
    (hCount : initial.indices 0=m+1) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hWords : ∀ i < m+1, NLAPolynomialDegree.readComplex initial.memory source i=p.coeff i) :
    let c := outputLayout radix m B arena
    ∃ steps final, execute (embedProgram before (radiiProgram radix) after stop) steps initial=some final ∧
      (embedProgram before (radiiProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 4 ∧
      final.indices 3518=c.leftBase ∧ final.indices 3519=c.rightBase ∧ final.indices 3520=c.workBase ∧
      (∀ i < zeroCount roots, final.memory (c.leftBase+i)=0 ∧
        final.memory (c.rightBase+i)=(1+relativeRadiusError m)*threshold B) ∧
      (∀ i : Fin m, EndpointSpec m B ‖roots i‖
        (final.memory (c.leftBase+i.val)) (final.memory (c.rightBase+i.val))) ∧
      Monotone (fun i : Fin m => final.memory (c.leftBase+i.val)) ∧
      Monotone (fun i : Fin m => final.memory (c.rightBase+i.val)) ∧
      (∃ cut ≤ m,
        (∀ i < cut, final.memory (c.leftBase+i)=0 ∧
          final.memory (c.rightBase+i)=(1+relativeRadiusError m)*threshold B) ∧
        (∀ i, cut ≤ i → i < m → 0 < final.memory (c.leftBase+i) ∧
          final.memory (c.rightBase+i)/final.memory (c.leftBase+i) ≤ 1+4*relativeRadiusError m)) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ c.workBase+Nat.clog 2 (B+9)+1 ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 3521 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 235 ≤ r → final.registers r=initial.registers r) ∧ steps ≤ clock radix m B := by
  let start : MachineState := {initial with pc := 0}
  obtain ⟨steps,result,he,hh,hpcF,hL,hU,hW,hZero,hSpec,hMonoL,hMonoU,hCut,hMem,hIdx,hReal,hClock⟩ :=
    radiiProgram_ordered_correct radix m B source arena hRadix hm p roots hFactor hOrder hCap
      hSeparate start rfl hCount hSource hArena hB hWords
  have hStart : relocateState before.length start=initial := by
    change {initial with pc := before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (radiiProgram radix) after stop steps start result he
  rw [hStart] at hTrace
  exact ⟨steps,relocateState before.length result,hTrace,
    embedProgram_halt_target before (radiiProgram radix) after stop result hh,
    by change before.length+result.pc=_;rw [hpcF],hL,hU,hW,hZero,hSpec,hMonoL,hMonoU,hCut,hMem,hIdx,hReal,hClock⟩

end NLAPolynomialRadiiOrdered
end
