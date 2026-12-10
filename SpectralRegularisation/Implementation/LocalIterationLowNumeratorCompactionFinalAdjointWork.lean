module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionDataWork

@[expose] public section

/-! Actual genuine q-by-d final adjoint. Its produced ordinary d-by-q
basis is obtained in linear rectangular time, without square padding. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionFinalAdjoint
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorLayout

def assignments : List Assignment := [
  .add 119050 119018 119093,.add 119051 119000 119093,.add 119052 119035 119093,
  .add 119053 119038 119093,.add 119054 119040 119093]

theorem assignments_protected (s : MachineState) (i : ℕ) (hi : Protected i) :
    (run assignments s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a∈assignments,119050 <= destination a ∧ destination a <= 119054 := by decide
  intro a ha he
  have hh:=hd a ha
  have hb:=protected_helper_banks i hi
  omega

theorem assignments_outside (s : MachineState) (i : ℕ) (hi : Outside i) :
    (run assignments s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a∈assignments,119050 <= destination a ∧ destination a <= 119054 := by decide
  intro a ha he
  have hh:=hd a ha
  unfold Outside at hi
  omega

theorem argument_values {original s : MachineState} {e q : ℕ} (h : Core original e q s) :
    let a:=run assignments s
    Core original e q a ∧ NLALocalIterationLowAdjointData.Inputs q (original.indices 0)
      (compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31))
      (finalAdjBuffer (original.indices 0) (original.indices 1) (original.indices 31))
      (finalBasis (original.indices 0) (original.indices 1) (original.indices 31)) a := by
  let a:=run assignments s
  have hc : Core original e q a:=h.transfer (assignments_protected s)
  have he:=NLANaturalIndexSSA.run_equations assignments (by decide) s
  refine ⟨hc,⟨?_,?_,?_,?_,?_⟩⟩
  · have h0:=he (.add 119050 119018 119093) (by simp [assignments])
    change a.indices 119050=a.indices 119018+a.indices 119093 at h0
    simpa only [hc.active,hc.zero,Nat.add_zero] using h0
  · have h0:=he (.add 119051 119000 119093) (by simp [assignments])
    change a.indices 119051=a.indices 119000+a.indices 119093 at h0
    simpa only [hc.rows,hc.zero,Nat.add_zero] using h0
  · have h0:=he (.add 119052 119035 119093) (by simp [assignments])
    change a.indices 119052=a.indices 119035+a.indices 119093 at h0
    simpa only [hc.compact_basis_star,hc.zero,Nat.add_zero] using h0
  · have h0:=he (.add 119053 119038 119093) (by simp [assignments])
    change a.indices 119053=a.indices 119038+a.indices 119093 at h0
    simpa only [hc.final_adj_buffer,hc.zero,Nat.add_zero] using h0
  · have h0:=he (.add 119054 119040 119093) (by simp [assignments])
    change a.indices 119054=a.indices 119040+a.indices 119093 at h0
    simpa only [hc.final_basis,hc.zero,Nat.add_zero] using h0

structure Result (original : MachineState) (e q : ℕ) (initial final : MachineState) : Prop extends Core original e q final where
  words : ∀ i : Fin (original.indices 0),∀ t : Fin q,readComplex final.memory
    (finalBasis (original.indices 0) (original.indices 1) (original.indices 31)) (i.val*q+t.val)=
      star (readComplex initial.memory
        (compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31)) (t.val*original.indices 0+i.val))
  memory : ∀ a,(a < finalAdjBuffer (original.indices 0) (original.indices 1) (original.indices 31) ∨
      finalAdjBuffer (original.indices 0) (original.indices 1) (original.indices 31)+2*q <= a) →
    (a < finalBasis (original.indices 0) (original.indices 1) (original.indices 31) ∨
      finalBasis (original.indices 0) (original.indices 1) (original.indices 31)+2*(original.indices 0*q) <= a) →
        final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem adjointChain_correct (original : MachineState) (e q : ℕ) (initial : MachineState)
    (h : Core original e q initial) (hq : q <= original.indices 1) :
    ∃ ticks final,ChainExecution [program assignments,NLALocalIterationLowAdjointProgram.adjointProgram]
      initial ticks final ∧ ticks <= NLALocalIterationLowAdjointProgram.clock q (original.indices 0)+7 ∧
      Result original e q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let S:=compactBasisStar d r F
  let T:=finalAdjBuffer d r F
  let D:=finalBasis d r F
  let a:=run assignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct assignments {initial with pc:=0} rfl
  obtain ⟨ha,hi⟩:=argument_values (h.output_pc 0)
  have hi0 : NLALocalIterationLowAdjointData.Inputs q d S T D {a with pc:=0}:=by exact {hi with}
  obtain ⟨tg,g,heG,hhG,htG,hG⟩:=NLALocalIterationLowAdjointExecution.adjointProgram_correct
    q d S T D {a with pc:=0} rfl hi0 (final_adjoint_gaps d r F q hq).1 (final_adjoint_gaps d r F q hq).2
  have hg : Core original e q g:=ha.transfer (fun i hi=>hG.indices i (by
    have hh:=protected_high i hi
    have hb:=protected_helper_banks i hi
    unfold NLALocalIterationLowAdjointData.Outside
    omega))
  have hmA : a.memory=initial.memory:=run_memory assignments {initial with pc:=0}
  have hResult : Result original e q initial g := by
    refine ⟨hg,?_,?_,?_,?_⟩
    · intro i t
      have w:=hG.words i t
      rw [hmA] at w
      exact w
    · intro x hxT hxD
      exact (hG.memory x hxT (by simpa only [D,d,Nat.mul_comm] using hxD)).trans (congrFun hmA x)
    · intro i hi
      exact (hG.indices i (by unfold Outside NLALocalIterationLowAdjointData.Outside at *;omega)).trans
        (assignments_outside {initial with pc:=0} i hi)
    · intro i hi
      exact (hG.registers i hi).trans (congrFun (run_reals assignments {initial with pc:=0}) i)
  let ticks:=5+1+(tg+1+0)
  have ht : ticks <= NLALocalIterationLowAdjointProgram.clock q (original.indices 0)+7 := by
    dsimp [ticks,d] at *
    omega
  exact ⟨ticks,g,.cons _ _ initial a g 5 _ heA hhA (.cons _ [] a g g tg 0 heG hhG (.nil g)),ht,hResult⟩

end NLALocalIterationLowNumeratorCompactionFinalAdjoint
end
