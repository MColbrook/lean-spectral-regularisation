module

public import SpectralRegularisation.Implementation.AdjugateMaximumCalleeWork
public import SpectralRegularisation.Implementation.AdjugateSelectionExecutionWork
public import SpectralRegularisation.Implementation.AdjugateReturnWork

@[expose] public section

noncomputable section
namespace NLAAdjugateTailExecution
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateCache NLAAdjugateLayout
open NLAAdjugateMinorAlgebra NLAAdjugateMaximumCallee NLAAdjugateSelectionExecution NLAAdjugateReturn

structure TailPost (k output : ℕ) (initial final : MachineState) : Prop where
 order : final.indices 0=k
 outputBase : final.indices 15=output
 outputEnd : final.indices 16=minorBase k output
 workspaceEnd : final.indices 17=NLAAdjugateLayout.workspaceEnd k output
 empty : k=0 → final.indices 1=0 ∧ final.indices 2=0 ∧ final.indices 3=0 ∧ final.registers 0=0
 positive : 0<k → ∃ q,q<k*k ∧ final.indices 1=q/k ∧ final.indices 2=q%k ∧ final.indices 3=1 ∧
  final.registers 0=Complex.normSq (readComplex final.memory output q) ∧
  (∀ p<k*k,‖readComplex final.memory output p‖ ≤ ‖readComplex final.memory output q‖) ∧
  (∀ p<k*k,‖readComplex final.memory output p‖=‖readComplex final.memory output q‖ → q ≤ p)
 memory : final.memory=initial.memory
 indexFrame : ∀ i,54100 ≤ i → final.indices i=initial.indices i
 realFrame : ∀ i,40 ≤ i → final.registers i=initial.registers i

theorem tail_zero (source output : ℕ) (s : MachineState)
 (hp : s.pc=address 11) (h : StaticCache 0 source output s) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ Halted adjugateProgram final ∧
 ticks ≤ (12*(0*0)+11)+(3*0+13)+8 ∧ TailPost 0 output s final := by
 obtain ⟨tm,a,hem,hpa,htm,hq,hv,hm,hca,him,hrm⟩:=maximum_stage_zero source output s hp h
 obtain ⟨b,hes,hpb,hcb,hrow,hcol,hflag,hms,hrs,his⟩:=selection_stage_zero source output a hpa hca
 obtain ⟨final,her,hh,h0,h1,h2,h3,h15,h16,h17,hmr,hrr,hir⟩:=
  return_execute 0 source output 0 0 0 b hpb hcb hrow hcol hflag
 have hex : execute adjugateProgram (tm+(5+8)) s=some final := by
  rw [execute_add,hem,Option.bind_some,execute_add,hes,Option.bind_some]
  exact her
 have hmFinal : final.memory=s.memory := by
  funext x
  exact (congrFun hmr x).trans ((congrFun hms x).trans (congrFun hm x))
 refine ⟨tm+(5+8),final,hex,hh,by omega,?_⟩
 refine ⟨h0,h15,h16,h17,?_,?_,hmFinal,?_,?_⟩
 · intro hz
   refine ⟨h1,h2,h3,?_⟩
   exact (congrFun hrr 0).trans ((congrFun hrs 0).trans hv)
 · intro hk
   omega
 · intro i hi
   exact (hir i hi).trans ((his i hi).trans (him i (by omega)))
 · intro i hi
   exact (congrFun hrr i).trans ((congrFun hrs i).trans (hrm i hi))

theorem tail_positive (k source output : ℕ) (s : MachineState)
 (hp : s.pc=address 11) (h : StaticCache k source output s) (hk : 0<k) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ Halted adjugateProgram final ∧
 ticks ≤ (12*(k*k)+11)+(3*k+13)+8 ∧ TailPost k output s final := by
 obtain ⟨tm,a,q,hem,hpa,htm,hq,hindex,hvalue,hmax,htie,hm,hca,him,hrm⟩:=maximum_stage_pos k source output s hp h hk
 obtain ⟨ts,b,hes,hpb,hts,hcb,hrow,hcol,hflag,hms,hrs,his⟩:=selection_stage_pos k source output q a hpa hca hk hq hindex
 obtain ⟨final,her,hh,h0,h1,h2,h3,h15,h16,h17,hmr,hrr,hir⟩:=
  return_execute k source output (q/k) (q%k) 1 b hpb hcb hrow hcol hflag
 have hex : execute adjugateProgram (tm+(ts+8)) s=some final := by
  rw [execute_add,hem,Option.bind_some,execute_add,hes,Option.bind_some]
  exact her
 have hmFinal : final.memory=s.memory := by
  funext x
  exact (congrFun hmr x).trans ((congrFun hms x).trans (congrFun hm x))
 refine ⟨tm+(ts+8),final,hex,hh,by omega,?_⟩
 refine ⟨h0,h15,h16,h17,?_,?_,hmFinal,?_,?_⟩
 · intro hz
   omega
 · intro hk'
   refine ⟨q,hq,h1,h2,h3,?_,?_,?_⟩
   · have hv : final.registers 0=‖readComplex s.memory output q‖^2 :=
      (congrFun hrr 0).trans ((congrFun hrs 0).trans hvalue)
     simpa only [hmFinal,Complex.normSq_eq_norm_sq] using hv
   · simpa only [hmFinal] using hmax
   · simpa only [hmFinal] using htie
 · intro i hi
   exact (hir i hi).trans ((his i hi).trans (him i (by omega)))
 · intro i hi
   exact (congrFun hrr i).trans ((congrFun hrs i).trans (hrm i hi))

theorem tail_execute (k source output : ℕ) (s : MachineState)
 (hp : s.pc=address 11) (h : StaticCache k source output s) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ Halted adjugateProgram final ∧
 ticks ≤ (12*(k*k)+11)+(3*k+13)+8 ∧ TailPost k output s final := by
 by_cases hz : k=0
 · subst k
   exact tail_zero source output s hp h
 · exact tail_positive k source output s hp h (by omega)

end NLAAdjugateTailExecution
end
