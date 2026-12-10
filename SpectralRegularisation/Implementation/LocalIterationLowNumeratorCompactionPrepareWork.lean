module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionDataWork

@[expose] public section

/-! Actual genuine r-by-r adjoint before compaction. It constructs the
ordinary H row table from the produced conjugated column table, preserving
all permanent factor metadata. No ready H table or trace is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionPrepare
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLAPolynomialDegree
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorCompactionProgram

theorem arguments_protected (s : MachineState) (i : ℕ) (hi : Protected i) :
    (run adjointAssignments s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a∈adjointAssignments,119050 <= destination a ∧ destination a <= 119054 := by decide
  intro a ha he
  have hh:=hd a ha
  have hb:=protected_helper_banks i hi
  omega

theorem arguments_outside (s : MachineState) (i : ℕ) (hi : Outside i) :
    (run adjointAssignments s).indices i=s.indices i := by
  apply run_index_outside
  have hd : ∀ a∈adjointAssignments,119050 <= destination a ∧ destination a <= 119054 := by decide
  intro a ha he
  have hh:=hd a ha
  unfold Outside at hi
  omega

theorem argument_values {original s : MachineState} {e q : ℕ} (h : Core original e q s) :
    let a:=run adjointAssignments s
    Core original e q a ∧ NLALocalIterationLowAdjointData.Inputs (original.indices 1) (original.indices 1)
      (coefficientStar (original.indices 0) (original.indices 1) (original.indices 31))
      (squareAdjBuffer (original.indices 0) (original.indices 1) (original.indices 31))
      (coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)) a := by
  let a:=run adjointAssignments s
  have hc : Core original e q a:=h.transfer (arguments_protected s)
  have he:=NLANaturalIndexSSA.run_equations adjointAssignments (by decide) s
  refine ⟨hc,⟨?_,?_,?_,?_,?_⟩⟩
  · have h0:=he (.add 119050 119001 119093) (by simp [adjointAssignments])
    change a.indices 119050=a.indices 119001+a.indices 119093 at h0
    simpa only [hc.width,hc.zero,Nat.add_zero] using h0
  · have h0:=he (.add 119051 119001 119093) (by simp [adjointAssignments])
    change a.indices 119051=a.indices 119001+a.indices 119093 at h0
    simpa only [hc.width,hc.zero,Nat.add_zero] using h0
  · have h0:=he (.add 119052 119021 119093) (by simp [adjointAssignments])
    change a.indices 119052=a.indices 119021+a.indices 119093 at h0
    simpa only [hc.coefficient_star,hc.zero,Nat.add_zero] using h0
  · have h0:=he (.add 119053 119033 119093) (by simp [adjointAssignments])
    change a.indices 119053=a.indices 119033+a.indices 119093 at h0
    simpa only [hc.square_adj_buffer,hc.zero,Nat.add_zero] using h0
  · have h0:=he (.add 119054 119034 119093) (by simp [adjointAssignments])
    change a.indices 119054=a.indices 119034+a.indices 119093 at h0
    simpa only [hc.coefficient_plain,hc.zero,Nat.add_zero] using h0

structure Result (original : MachineState) (e q : ℕ) (initial final : MachineState) : Prop extends Core original e q final where
  words : ∀ i j : Fin (original.indices 1),readComplex final.memory
    (coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)) (i.val*original.indices 1+j.val)=
      coefficients original initial i j
  memory : ∀ a,(a < squareAdjBuffer (original.indices 0) (original.indices 1) (original.indices 31) ∨
      squareAdjBuffer (original.indices 0) (original.indices 1) (original.indices 31)+2*original.indices 1 <= a) →
    (a < coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31) ∨
      coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)+2*(original.indices 1*original.indices 1) <= a) →
        final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

theorem adjointChain_correct (original : MachineState) (e q : ℕ) (initial : MachineState)
    (h : Core original e q initial) :
    ∃ ticks final,ChainExecution [program adjointAssignments,NLALocalIterationLowAdjointProgram.adjointProgram]
      initial ticks final ∧ ticks <= NLALocalIterationLowAdjointProgram.clock (original.indices 1) (original.indices 1)+7 ∧
      Result original e q initial final := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let S:=coefficientStar d r F
  let T:=squareAdjBuffer d r F
  let D:=coefficientPlain d r F
  let a:=run adjointAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct adjointAssignments {initial with pc:=0} rfl
  obtain ⟨ha,hi⟩:=argument_values (h.output_pc 0)
  have hi0 : NLALocalIterationLowAdjointData.Inputs r r S T D {a with pc:=0}:=by exact {hi with}
  obtain ⟨tg,g,heG,hhG,htG,hG⟩:=NLALocalIterationLowAdjointExecution.adjointProgram_correct
    r r S T D {a with pc:=0} rfl hi0 (coefficient_adjoint_gaps d r F).1 (coefficient_adjoint_gaps d r F).2
  have hg : Core original e q g:=ha.transfer (fun i hi=>hG.indices i (by
    have hh:=protected_high i hi
    have hb:=protected_helper_banks i hi
    unfold NLALocalIterationLowAdjointData.Outside
    omega))
  have hmA : a.memory=initial.memory:=run_memory adjointAssignments {initial with pc:=0}
  have hResult : Result original e q initial g := by
    refine ⟨hg,?_,?_,?_,?_⟩
    · intro i j
      have w:=hG.words i j
      rw [hmA] at w
      change readComplex g.memory D (i.val*r+j.val)=star (readComplex initial.memory S (j.val*r+i.val))
      exact w
    · intro x hxT hxD
      exact (hG.memory x hxT hxD).trans (congrFun hmA x)
    · intro i hi
      exact (hG.indices i (by unfold Outside NLALocalIterationLowAdjointData.Outside at *;omega)).trans
        (arguments_outside {initial with pc:=0} i hi)
    · intro i hi
      exact (hG.registers i hi).trans (congrFun (run_reals adjointAssignments {initial with pc:=0}) i)
  let ticks:=5+1+(tg+1+0)
  have ht : ticks <= NLALocalIterationLowAdjointProgram.clock (original.indices 1) (original.indices 1)+7 := by
    dsimp [ticks,r] at *
    omega
  exact ⟨ticks,g,.cons _ _ initial a g 5 _ heA hhA (.cons _ [] a g g tg 0 heG hhG (.nil g)),ht,hResult⟩

end NLALocalIterationLowNumeratorCompactionPrepare
end
