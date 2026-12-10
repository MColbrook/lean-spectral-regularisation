module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingSetupWork
public import SpectralRegularisation.Implementation.QuotientPolynomialPackingLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientPolynomialPackingProgram NLAQuotientPolynomialPackingCalls
open NLAQuotientPolynomialPackingCached NLAQuotientPolynomialPackingInvariant
open NLAQuotientPolynomialPackingLoop

structure Result (m b source output : ℕ) (initial final : MachineState) : Prop where
  metadata : final.indices 0=2*m ∧ final.indices 1=2*b ∧ final.indices 15=output ∧
    final.indices 16=output+8*m*b ∧ final.indices 17=output+8*m*b ∧ final.indices 18=output+8*m*b
  values : ∀r,r<2*m → ∀i,i<2*b →
    readComplex final.memory output (r*(2*b)+i)=
      if r<m ∧ i<b then readComplex initial.memory source (r*b+i) else 0
  memoryFrame : ∀x,x<output ∨ output+8*m*b ≤ x → final.memory x=initial.memory x
  indexFrame : ∀i,66200 ≤ i → final.indices i=initial.indices i
  realFrame : ∀i,10 ≤ i → final.registers i=initial.registers i

theorem packingProgram_correct (m b source output : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hm : initial.indices 66000=m) (hb : initial.indices 66001=b)
    (hs : initial.indices 66002=source) (ho : initial.indices 66003=output)
    (hsep : source+2*m*b ≤ output) :
    ∃ticks final,execute packingProgram ticks initial=some final ∧ Halted packingProgram final ∧
      final.pc=address 8 ∧ Result m b source output initial final ∧ ticks ≤ packingClock m b := by
  obtain ⟨t0,s0,e0,p0,h0,c0⟩:=NLAQuotientPolynomialPackingSetup.setup_execution m b source output initial hp hm hb hs ho
  obtain ⟨t1,s1,e1,p1,h1,c1⟩:=loop_execution m b source output initial s0 p0 hsep h0
  let final:=prepared 7 8 returnAssignments s1
  have e2 : execute packingProgram 7 s1=some final :=
    NLAQuotientPolynomialPackingCalls.setup_execution 7 8 returnAssignments (by decide) rfl s1 p1
  have hResult : Result m b source output initial final := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [final,prepared_indices] using return_ready m b source output m s1 h1.cached
    · intro r hr i hi
      rw [show final.memory=s1.memory from prepared_memory 7 8 returnAssignments s1]
      exact h1.values r hr i hi
    · intro x hx
      exact (congrFun (prepared_memory 7 8 returnAssignments s1) x).trans (h1.memoryFrame x hx)
    · intro i hi
      rw [show final.indices=(run returnAssignments s1).indices from
        prepared_indices 7 8 returnAssignments s1,
        assignments_high returnAssignments (Or.inr (Or.inr (Or.inr rfl))) s1 i hi]
      exact h1.indexFrame i hi
    · intro i hi
      exact (congrFun (prepared_reals 7 8 returnAssignments s1) i).trans (h1.realFrame i hi)
  refine ⟨t0+t1+7,final,?_,program_halted final rfl,rfl,hResult,?_⟩
  · rw [execute_add,execute_add,e0,Option.bind_some,e1,Option.bind_some,e2]
  · unfold packingClock
    omega

end NLAQuotientPolynomialPackingRoot
