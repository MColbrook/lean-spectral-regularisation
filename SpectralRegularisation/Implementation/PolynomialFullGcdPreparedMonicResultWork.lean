module

public import SpectralRegularisation.Implementation.PolynomialFullGcdResultCopyExecutionWork

@[expose] public section

/-! Ordinary source-preserving result frontend: charged fresh copies followed
by actual discovered-leading-coefficient normalization of all three arrays. -/
noncomputable section
namespace NLAPolynomialFullGcdPreparedMonicResult
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn NLAPolynomialFullGcdResultCopyProgram
open NLAPolynomialFullGcdResultCopyExecution NLAPolynomialFullGcdMonicResultExecution
open NLAComplexPolynomialScale

def preparedMonicResultProgram : Program := sequence copyResultProgram
  NLAPolynomialFullGcdMonicResultProgram.normalizeResultProgram

theorem preparedMonicResultProgram_correct (N cap cbase rbase frontier : ℕ)
    (c a b : Polynomial ℂ) (hc : c≠0) (hN : N=c.natDegree+1) (hCount : N ≤ cap)
    (ha : a.degree < (cap : WithBot ℕ)) (hb : b.degree < (cap : WithBot ℕ))
    (hCBefore : cbase+2*N ≤ frontier) (hRowsBefore : rbase+4*cap ≤ frontier)
    (initial : MachineState) (hpc : initial.pc=0) (hn : initial.indices 0=N)
    (hcb : initial.indices 15=cbase) (hrb : initial.indices 16=rbase)
    (hcap : initial.indices 17=cap) (hfront : initial.indices 18=frontier)
    (wc : ∀ i < N,readComplex initial.memory cbase i=c.coeff i)
    (wa : ∀ i < cap,readComplex initial.memory rbase i=a.coeff i)
    (wb : ∀ i < cap,readComplex initial.memory (rbase+2*cap) i=b.coeff i) :
    ∃ ticks final,execute preparedMonicResultProgram ticks initial=some final ∧
      Halted preparedMonicResultProgram final ∧ final.indices 0=N ∧ final.indices 1=c.natDegree ∧
      final.indices 15=frontier ∧ final.indices 16=frontier+2*cap ∧ final.indices 17=cap ∧
      final.indices 18=frontier+6*cap ∧ final.indices 19=frontier+4*cap ∧
      leadingValue final=c.leadingCoeff ∧
      (∀ i < N,readComplex final.memory frontier i=(scaledPolynomial c c.leadingCoeff).coeff i) ∧
      (∀ i < cap,readComplex final.memory (frontier+2*cap) i=(scaledPolynomial a c.leadingCoeff).coeff i) ∧
      (∀ i < cap,readComplex final.memory (frontier+4*cap) i=(scaledPolynomial b c.leadingCoeff).coeff i) ∧
      (∀ x,x < frontier ∨ frontier+6*cap ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,16020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=initial.registers i) ∧ ticks ≤ 30*N+93*cap+186 := by
  have support : c.degree < (N : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hc,hN]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  obtain ⟨tc,u,eu,su,un,uc,ua,uk,uf,cC,cA,cB,um,ui,ur,costC⟩:=
    copyResultProgram_correct N cap cbase rbase frontier c a b hCount support ha hb hCBefore hRowsBefore
      initial hpc hn hcb hrb hcap hfront wc wa wb
  obtain ⟨tn,v,ev,sv,vn,vd,vc,va,vk,vf,vb,vl,wC,wA,wB,monic,vm,vi,vr,costN⟩:=
    normalizeResultProgram_correct N cap frontier (frontier+2*cap) (frontier+6*cap) c a b hc hN ha hb
      (by omega) (by omega) {u with pc:=0} rfl un uc ua uk uf
      (by intro i hi;exact cC i (by omega)) cA (by simpa [show frontier+2*cap+2*cap=frontier+4*cap by omega] using cB)
  have whole:=sequence_execute copyResultProgram NLAPolynomialFullGcdMonicResultProgram.normalizeResultProgram
    tc tn initial u v eu su ev sv
  refine ⟨tc+1+tn,relocateState copyResultProgram.length v,whole.1,whole.2,vn,vd,vc,va,vk,vf,?_,vl,wC,wA,?_,?_,?_,?_,by omega⟩
  · change v.indices 19=frontier+4*cap
    simpa only [show frontier+2*cap+2*cap=frontier+4*cap by omega] using vb
  · simpa only [relocateState,show frontier+2*cap+2*cap=frontier+4*cap by omega] using wB
  · intro x hx
    exact (vm x (by omega) (by omega)).trans (um x hx)
  · intro i hi
    exact (vi i hi).trans (ui i hi)
  · intro i hi
    exact (vr i hi).trans (ur i (by omega))

end NLAPolynomialFullGcdPreparedMonicResult
end
