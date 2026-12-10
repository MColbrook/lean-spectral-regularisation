module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicResultProgramWork

@[expose] public section

/-! Charged saved-pointer and genuine leading-coefficient normalization prefix.
This consumes ordinary polynomial words; no leading coefficient is supplied. -/
noncomputable section
namespace NLAPolynomialFullGcdMonicResultPrefix
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn NLAPolynomialFullGcdMonicResultProgram
open NLAPolynomialNormalization

theorem output_relocate (N base off : ℕ) (p : Polynomial ℂ) (s v : MachineState)
    (out : NormalizationOutput N base p s v) :
    NormalizationOutput N base p s (relocateState off v) := by
  exact ⟨out.degree,out.count,out.count_le,out.leading,out.coefficients,out.support,
    out.monic,out.recovery,out.memory,out.input_count,out.indices,out.registers⟩

theorem prefixProgram_correct (N base : ℕ) (p : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc=0) (hN : initial.indices 0=N) (hBase : initial.indices 15=base)
    (hp : p.degree < (N : WithBot ℕ))
    (hWords : ∀ i < N, readComplex initial.memory base i=p.coeff i) :
    ∃ ticks final, execute prefixProgram ticks initial=some final ∧ Halted prefixProgram final ∧
      NormalizationOutput N base p (run saveAssignments initial) final ∧
      final.indices 16000=initial.indices 0 ∧ final.indices 16001=initial.indices 15 ∧
      final.indices 16002=initial.indices 16 ∧ final.indices 16003=initial.indices 17 ∧
      final.indices 16004=initial.indices 18 ∧ final.indices 16010=0 ∧ final.indices 16011=2 ∧
      final.indices 15=base ∧
      (∀ i, 16020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=initial.registers i) ∧ ticks ≤ 30*N+26 := by
  let ready:=run saveAssignments initial
  obtain ⟨hz,ht,hn,hb,hr,hc,hf,hn0,hb15⟩:=save_values initial
  obtain ⟨tn,v,en,sn,pcn,out,cost⟩:=normalizationProgram_correct N base p {ready with pc:=0} rfl
    (hn0.trans hN) (hb15.trans hBase) hp hWords
  have outReady : NormalizationOutput N base p ready v :=
    ⟨out.degree,out.count,out.count_le,out.leading,out.coefficients,out.support,
      out.monic,out.recovery,out.memory,out.input_count,out.indices,out.registers⟩
  obtain ⟨es,ss,_⟩:=program_correct saveAssignments initial hpc
  have whole:=sequence_execute (program saveAssignments) normalizationProgram 7 tn initial ready v es ss en sn
  refine ⟨7+1+tn,relocateState (program saveAssignments).length v,whole.1,whole.2,
    output_relocate N base _ p ready v outReady,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · exact (out.indices 16000 (by decide) (by decide)).trans hn
  · exact (out.indices 16001 (by decide) (by decide)).trans hb
  · exact (out.indices 16002 (by decide) (by decide)).trans hr
  · exact (out.indices 16003 (by decide) (by decide)).trans hc
  · exact (out.indices 16004 (by decide) (by decide)).trans hf
  · exact (out.indices 16010 (by decide) (by decide)).trans hz
  · exact (out.indices 16011 (by decide) (by decide)).trans ht
  · exact (out.indices 15 (by decide) (by decide)).trans (hb15.trans hBase)
  · intro i hi
    exact (out.indices i (by omega) (by omega)).trans
      (assignment_frame initial saveAssignments (by simp) i hi)
  · intro i hi
    exact (out.registers i hi).trans (congrFun (run_reals saveAssignments initial) i)

end NLAPolynomialFullGcdMonicResultPrefix
end
