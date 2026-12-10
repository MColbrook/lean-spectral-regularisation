module

public import SpectralRegularisation.Implementation.QuotientPolynomialFoldSetupWork
public import SpectralRegularisation.Implementation.QuotientPolynomialFoldLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientPolynomialFoldProgram NLAQuotientPolynomialFoldCalls
open NLAQuotientPolynomialFoldCached NLAQuotientPolynomialFoldInvariant
open NLAQuotientPolynomialFoldLoop

structure Result (L D source output : ℕ) (initial final : MachineState) : Prop where
  metadata : final.indices 0=L ∧ final.indices 1=D ∧ final.indices 15=output ∧
    final.indices 16=output+2*L*D ∧ final.indices 17=output+2*L*D ∧ final.indices 18=output+2*L*D
  values : ∀r,r<L → ∀i,i<D →
    readComplex final.memory output (r*D+i)=
      foldedValue D source initial.memory r i
  memoryFrame : ∀x,x<output ∨ output+2*L*D ≤ x → final.memory x=initial.memory x
  indexFrame : ∀i,67200 ≤ i → final.indices i=initial.indices i
  realFrame : ∀i,10 ≤ i → final.registers i=initial.registers i

theorem foldProgram_correct (L D source output : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hL : initial.indices 67000=L) (hD : initial.indices 67001=D)
    (hs : initial.indices 67002=source) (ho : initial.indices 67003=output)
    (hsep : source+4*L*D ≤ output ∨ output+2*L*D ≤ source) :
    ∃ticks final,execute foldProgram ticks initial=some final ∧ Halted foldProgram final ∧
      final.pc=address 7 ∧ Result L D source output initial final ∧ ticks ≤ foldClock L D := by
  obtain ⟨s0,e0,p0,h0⟩:=NLAQuotientPolynomialFoldSetup.setup_execution L D source output initial hp hL hD hs ho
  obtain ⟨t1,s1,e1,p1,h1,c1⟩:=loop_execution L D source output initial s0 p0 hsep h0
  let final:=prepared 6 7 returnAssignments s1
  have e2 : execute foldProgram 7 s1=some final :=
    NLAQuotientPolynomialFoldCalls.setup_execution 6 7 returnAssignments (by decide) rfl s1 p1
  have hResult : Result L D source output initial final := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [final,prepared_indices] using return_ready L D source output L s1 h1.cached
    · intro r hr i hi
      rw [show final.memory=s1.memory from prepared_memory 6 7 returnAssignments s1]
      exact h1.values r hr i hi
    · intro x hx
      exact (congrFun (prepared_memory 6 7 returnAssignments s1) x).trans (h1.memoryFrame x hx)
    · intro i hi
      rw [show final.indices=(run returnAssignments s1).indices from
        prepared_indices 6 7 returnAssignments s1,
        assignments_high returnAssignments (Or.inr (Or.inr (Or.inr rfl))) s1 i hi]
      exact h1.indexFrame i hi
    · intro i hi
      exact (congrFun (prepared_reals 6 7 returnAssignments s1) i).trans (h1.realFrame i hi)
  refine ⟨15+t1+7,final,?_,program_halted final rfl,rfl,hResult,?_⟩
  · rw [execute_add,execute_add,e0,Option.bind_some,e1,Option.bind_some,e2]
  · unfold foldClock
    omega

end NLAQuotientPolynomialFoldRoot
