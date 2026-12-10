module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicResultProgramWork

@[expose] public section

/-! Each actual in-place Bezout-row normalization is charged, with memory and
caller-state frames. The scalar is the real/imaginary pair already computed
by the genuine polynomial normalizer. -/
noncomputable section
namespace NLAPolynomialFullGcdMonicResultRows
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn NLAPolynomialFullGcdMonicResultProgram
open NLAComplexPolynomialScale

theorem row_index_frame (second : Bool) (s : MachineState) (i : ℕ)
    (h15 : i≠15) (h16 : i≠16) (h12 : i≠16012) :
    (run (rowAssignments second) s).indices i=s.indices i := by
  apply run_index_outside
  cases second <;> simp [rowAssignments,destination] <;> omega

theorem rowProgram_correct (second : Bool) (cap base : ℕ) (p : Polynomial ℂ) (c : ℂ)
    (initial : MachineState) (hpc : initial.pc=0) (hz : initial.indices 16010=0)
    (ht : initial.indices 16011=2) (hcap : initial.indices 16003=cap)
    (hbase : initial.indices 16002+(if second then 2*cap else 0)=base)
    (hinput : leadingValue initial=c) (hc : c≠0) (hp : p.degree < (cap : WithBot ℕ))
    (hWords : ∀ i < cap, readComplex initial.memory base i=p.coeff i) :
    ∃ final, execute (rowProgram second) (18*cap+(if second then 11 else 10)) initial=some final ∧
      Halted (rowProgram second) final ∧ final.indices 15=base ∧ final.indices 16=cap ∧
      leadingValue final=c ∧
      (∀ i < cap, readComplex final.memory base i=(scaledPolynomial p c).coeff i) ∧
      (∀ x, x < base ∨ base+2*cap ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 7 ≤ i → i≠15 → i≠16 → i≠16012 → final.indices i=initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i=initial.registers i) ∧
      final.indices 0=initial.indices 0 ∧ final.indices 1=initial.indices 1 := by
  let ready:=run (rowAssignments second) initial
  obtain ⟨hb,hn⟩:=row_values second initial hz ht
  have baseReady : ready.indices 15=base := by simpa only [hcap] using hb.trans (by simpa [hcap] using hbase)
  have countReady : ready.indices 16=cap := hn.trans hcap
  have memReady : ready.memory=initial.memory := run_memory (rowAssignments second) initial
  have regReady : ready.registers=initial.registers := run_reals (rowAssignments second) initial
  obtain ⟨v,ev,sv,pcv,capv,endv,iv,cv,coeff,deg,rec,mem,ix,reg,zero,one⟩:=
    scaleProgram_correct cap base p c {ready with pc:=0} rfl baseReady countReady (by simpa only [leadingValue,regReady] using hinput) (Or.inr hc) hp
      (by simpa only [memReady] using hWords)
  obtain ⟨ea,sa,_⟩:=program_correct (rowAssignments second) initial hpc
  have whole:=sequence_execute (program (rowAssignments second)) scaleProgram
    (rowAssignments second).length (18*cap+7) initial ready v ea sa ev sv
  refine ⟨relocateState (program (rowAssignments second)).length v,?_,whole.2,?_,capv,cv,coeff,?_,?_,?_,?_,?_⟩
  · have clock : (rowAssignments second).length+1+(18*cap+7)=18*cap+(if second then 11 else 10) := by
      cases second <;> simp [rowAssignments] <;> omega
    simpa only [rowProgram,clock] using whole.1
  · exact (ix 15 (by decide)).trans baseReady
  · simpa only [relocateState,memReady] using mem
  · intro i hi h15 h16 h12
    exact (ix i hi).trans (row_index_frame second initial i h15 h16 h12)
  · intro i hi
    exact (reg i hi).trans (congrFun (run_reals (rowAssignments second) initial) i)
  · exact zero.trans (row_index_frame second initial 0 (by decide) (by decide) (by decide))
  · exact one.trans (row_index_frame second initial 1 (by decide) (by decide) (by decide))

end NLAPolynomialFullGcdMonicResultRows
end
