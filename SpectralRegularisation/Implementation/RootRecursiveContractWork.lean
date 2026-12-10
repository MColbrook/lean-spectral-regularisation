module

public import SpectralRegularisation.Implementation.RootRecursiveReturnRouterWork
public import SpectralRegularisation.Implementation.RootStableResultWork

@[expose] public section

/-! Common actual recursive-call induction contract and return transport.
SolvesDegree is a proof property of the SAME fixed4/2 instruction list, not
a RAM input, opcode or supplied execution oracle. The whole recursion must
discharge it by strong induction on degree. Return routing preserves the
complete stable root result, including its effective coefficient precision. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveContract
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootStableResult NLARootRecursiveCoreProgram NLARootRecursiveReturnRouter

def SolvesDegree (m : ℕ) : Prop :=
  ∀ (b source arena : ℕ) (p : ℂ[X]),p.Monic → p.natDegree=m →
  (∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) → source+2*(m+1) ≤ arena →
  ∀ initial : MachineState,initial.pc=label 4 2 0 → initial.indices 0=m →
  initial.indices 4500=b → initial.indices 15=source → initial.indices 17=arena →
  (∀ j<m+1,readComplex initial.memory source j=p.coeff j) →
  ∃ ticks final,execute fixedProgram ticks initial=some final ∧
    final.pc=label 4 2 20 ∧ RootCallPost m b arena p initial final

theorem post_after_router {m b arena : ℕ} {p : ℂ[X]} {initial child final : MachineState}
    (post : RootCallPost m b arena p initial child)
    (hmemory : final.memory=child.memory) (hreals : final.registers=child.registers)
    (hindices : ∀ i,i≠33524 → final.indices i=child.indices i) :
    RootCallPost m b arena p initial final := by
  have h18 : final.indices 18=child.indices 18 := hindices 18 (by decide)
  have h19 : final.indices 19=child.indices 19 := hindices 19 (by decide)
  have h20 : final.indices 20=child.indices 20 := hindices 20 (by decide)
  have h5 : final.indices 5=child.indices 5 := hindices 5 (by decide)
  have hPhase : final.indices 33000=child.indices 33000 := hindices 33000 (by decide)
  refine ⟨⟨h18.trans post.count,?_,?_,?_,h5.trans post.stack,?_,?_,?_⟩,
    h19.trans post.output_exact,h20.trans post.frontier_exact,hPhase.trans post.return_phase⟩
  · rw [h19];exact post.output_lower
  · rw [h19,h20];exact post.fresh
  · rw [hmemory,h19];exact post.root_words
  · intro x hx;rw [hmemory];exact post.memory_prefix x hx
  · intro i hi;exact (hindices i (by omega)).trans (post.index_frame i hi)
  · intro i hi;rw [hreals];exact post.real_frame i hi

theorem route_child {m b arena : ℕ} {p : ℂ[X]} {initial child : MachineState}
    (post : RootCallPost m b arena p initial child)
    (hpc : child.pc=label 4 2 20) (phase : ℕ) (hPhase : phase<4)
    (hValue : initial.indices 33000=phase) :
    ∃ ticks final,execute fixedProgram ticks child=some final ∧ ticks≤6 ∧
      final.pc=label 4 2 (returnStage phase) ∧
      RootCallPost m b arena p initial final ∧ final.memory=child.memory ∧
      final.registers=child.registers ∧ (∀ i,i≠33524 → final.indices i=child.indices i) := by
  obtain ⟨ticks,final,hRun,hClock,hPc,hP,hMem,hReal,hIndex⟩:=
    route_correct 4 2 phase hPhase child hpc (post.return_phase.trans hValue)
  exact ⟨ticks,final,hRun,hClock,hPc,post_after_router post hMem hReal hIndex,hMem,hReal,hIndex⟩

end NLARootRecursiveContract
end
