module

public import SpectralRegularisation.Implementation.PolynomialFullGcdResultCopyProgramWork

@[expose] public section

/-! Complete source-preserving actual copy/pad of the computed result triple.
All padded zeros, metadata operations and two call transfers are charged. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdResultCopyExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn NLAPolynomialFullGcdResultCopyProgram

theorem copyResultProgram_correct (N cap cbase rbase frontier : ℕ) (c a b : Polynomial ℂ)
    (hCount : N ≤ cap) (hc : c.degree  <  (N : WithBot ℕ))
    (ha : a.degree  <  (cap : WithBot ℕ)) (hb : b.degree  <  (cap : WithBot ℕ))
    (hCBefore : cbase+2*N ≤ frontier) (hRowsBefore : rbase+4*cap ≤ frontier)
    (initial : MachineState) (hpc : initial.pc=0) (hn : initial.indices 0=N)
    (hcb : initial.indices 15=cbase) (hrb : initial.indices 16=rbase)
    (hcap : initial.indices 17=cap) (hfront : initial.indices 18=frontier)
    (wc : ∀ i  <  N,readComplex initial.memory cbase i=c.coeff i)
    (wa : ∀ i  <  cap,readComplex initial.memory rbase i=a.coeff i)
    (wb : ∀ i  <  cap,readComplex initial.memory (rbase+2*cap) i=b.coeff i) :
    ∃ ticks final,execute copyResultProgram ticks initial=some final ∧ Halted copyResultProgram final ∧
      final.indices 0=N ∧ final.indices 15=frontier ∧ final.indices 16=frontier+2*cap ∧
      final.indices 17=cap ∧ final.indices 18=frontier+6*cap ∧
      (∀ i  <  cap,readComplex final.memory frontier i=c.coeff i) ∧
      (∀ i  <  cap,readComplex final.memory (frontier+2*cap) i=a.coeff i) ∧
      (∀ i  <  cap,readComplex final.memory (frontier+4*cap) i=b.coeff i) ∧
      (∀ x,x < frontier ∨ frontier+6*cap ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,16020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,1 ≤ i → final.registers i=initial.registers i) ∧ ticks ≤ 57*cap+129 := by
  let ready:=run setupAssignments initial
  obtain ⟨rz,rt,rn,rc,rr,rk,rf,rP,rOut,rC,rCN,rA,rAN,rB,rBN⟩:=setup_values initial
  have counts (j : ℕ) (hj : j < 3) : ready.indices (1401+2*j)=(if j=0 then N else cap) := by
    interval_cases j
    · exact rCN.trans hn
    · exact rAN.trans hcap
    · exact rBN.trans hcap
  have sources (j : ℕ) (hj : j < 3) : ready.indices (1400+2*j)=(if j=0 then cbase else if j=1 then rbase else rbase+2*cap) := by
    interval_cases j
    · exact rC.trans hcb
    · exact rA.trans hrb
    · simpa [ready,hrb,hcap] using rB
  obtain ⟨tt,v,et,st,pct,coeff,mem,ix,reg,cost⟩:=
    NLAPolynomialTablePadMachine.tablesProgram_correct 3 cap frontier (NLAPolynomialFullGcdResultCopyProgram.inputPolynomial c a b) {ready with pc:=0}
      rfl (by decide) (rP.trans hcap) (rOut.trans hfront)
      (by intro j hj;rw [counts j hj];split_ifs;exact hCount;exact le_rfl)
      (by intro j hj;rw [counts j hj];interval_cases j
          · exact hc
          · exact ha
          · exact hb)
      (by intro j hj;rw [sources j hj,counts j hj];interval_cases j <;> simp <;> omega)
      (by intro j hj i hi;rw [sources j hj];rw [counts j hj] at hi;interval_cases j
          · exact wc i hi
          · exact wa i hi
          · exact wb i hi)
  have iv (i : ℕ) (hi : 16000 ≤ i) : v.indices i=ready.indices i := ix i (by omega) (by omega) (by omega)
  have fv : v.indices 16004=frontier := (iv 16004 (by decide)).trans (rf.trans hfront)
  have kv : v.indices 16003=cap := (iv 16003 (by decide)).trans (rk.trans hcap)
  let out:=run returnAssignments {v with pc:=0}
  obtain ⟨er,sr,_⟩:=program_correct returnAssignments {v with pc:=0} rfl
  have inner:=sequence_execute (NLAPolynomialTablePadMachine.tablesProgram 3) (program returnAssignments)
    tt 8 {ready with pc:=0} v out et st er sr
  obtain ⟨es,ss,_⟩:=program_correct setupAssignments initial hpc
  have whole:=sequence_execute (program setupAssignments)
    (sequence (NLAPolynomialTablePadMachine.tablesProgram 3) (program returnAssignments))
    16 (tt+1+8) initial ready (relocateState (NLAPolynomialTablePadMachine.tablesProgram 3).length out) es ss inner.1 inner.2
  obtain ⟨on,oc,oa,ok,of⟩:=return_values {v with pc:=0}
    ((iv 16010 (by decide)).trans rz) ((iv 16011 (by decide)).trans rt)
  refine ⟨16+1+(tt+1+8),_,whole.1,whole.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · exact on.trans ((iv 16000 (by decide)).trans (rn.trans hn))
  · exact oc.trans ((iv 16004 (by decide)).trans (rf.trans hfront))
  · change out.indices 16=frontier+2*cap
    simpa only [out,fv,kv] using oa
  · exact ok.trans ((iv 16003 (by decide)).trans (rk.trans hcap))
  · change out.indices 18=frontier+6*cap
    simpa only [out,fv,kv] using of
  · simpa only [relocateState,out,run_memory,NLAPolynomialFullGcdResultCopyProgram.inputPolynomial,Nat.mul_zero,Nat.add_zero] using coeff 0 (by decide)
  · simpa only [relocateState,out,run_memory,NLAPolynomialFullGcdResultCopyProgram.inputPolynomial,Nat.mul_one] using coeff 1 (by decide)
  · have arith : frontier+2*cap*2=frontier+4*cap := by omega
    simpa only [relocateState,out,run_memory,NLAPolynomialFullGcdResultCopyProgram.inputPolynomial,arith] using coeff 2 (by decide)
  · intro x hx
    change out.memory x=initial.memory x
    rw [run_memory]
    exact (mem x (by omega)).trans (congrFun (run_memory setupAssignments initial) x)
  · intro i hi
    exact (assignments_frame {v with pc:=0} returnAssignments (by simp) i hi).trans
      ((iv i (by omega)).trans (assignments_frame initial setupAssignments (by simp) i hi))
  · intro i hi
    change out.registers i=initial.registers i
    rw [run_reals]
    exact (reg i hi).trans (congrFun (run_reals setupAssignments initial) i)

end NLAPolynomialFullGcdResultCopyExecution
end
