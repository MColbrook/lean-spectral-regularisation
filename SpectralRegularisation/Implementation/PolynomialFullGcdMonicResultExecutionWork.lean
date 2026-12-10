module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicResultPrefixWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicResultTailWork

@[expose] public section

/-! Complete121-entry ordinary result normalization. The actual leading
coefficient is discovered from C, and both computed Bezout rows are divided
by that same nonzero scalar. This is a client, not an inverse oracle. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdMonicResultExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn NLAPolynomialFullGcdMonicResultProgram
open NLAPolynomialFullGcdMonicResultPrefix NLAPolynomialFullGcdMonicResultTail
open NLAPolynomialNormalization NLAComplexPolynomialScale

theorem normalizeResultProgram_correct (N cap cbase rbase frontier : ℕ)
    (Cpoly a b : Polynomial ℂ) (hC : Cpoly≠0) (hN : N=Cpoly.natDegree+1)
    (ha : a.degree < (cap : WithBot ℕ)) (hb : b.degree < (cap : WithBot ℕ))
    (hSep : cbase+2*N ≤ rbase) (hEnd : rbase+4*cap ≤ frontier)
    (initial : MachineState) (hpc : initial.pc=0) (hn : initial.indices 0=N)
    (hcb : initial.indices 15=cbase) (hrb : initial.indices 16=rbase)
    (hcap : initial.indices 17=cap) (hfront : initial.indices 18=frontier)
    (wc : ∀ i < N, readComplex initial.memory cbase i=Cpoly.coeff i)
    (wa : ∀ i < cap, readComplex initial.memory rbase i=a.coeff i)
    (wb : ∀ i < cap, readComplex initial.memory (rbase+2*cap) i=b.coeff i) :
    ∃ ticks final, execute normalizeResultProgram ticks initial=some final ∧
      Halted normalizeResultProgram final ∧ final.indices 0=N ∧ final.indices 1=Cpoly.natDegree ∧
      final.indices 15=cbase ∧ final.indices 16=rbase ∧ final.indices 17=cap ∧
      final.indices 18=frontier ∧ final.indices 19=rbase+2*cap ∧ leadingValue final=Cpoly.leadingCoeff ∧
      (∀ i < N,readComplex final.memory cbase i=(scaledPolynomial Cpoly Cpoly.leadingCoeff).coeff i) ∧
      (∀ i < cap,readComplex final.memory rbase i=(scaledPolynomial a Cpoly.leadingCoeff).coeff i) ∧
      (∀ i < cap,readComplex final.memory (rbase+2*cap) i=(scaledPolynomial b Cpoly.leadingCoeff).coeff i) ∧
      (scaledPolynomial Cpoly Cpoly.leadingCoeff).Monic ∧
      (∀ x, (x<cbase ∨ cbase+2*N≤x) → (x<rbase ∨ rbase+4*cap≤x) → final.memory x=initial.memory x) ∧
      (∀ i, 16020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=initial.registers i) ∧ ticks ≤ 30*N+36*cap+56 := by
  have supportC : Cpoly.degree < (N : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hC,hN]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  obtain ⟨tp,u,ep,sp,out,un,uc,ur,uk,uf,uz,ut,ub,ui,ureal,costP⟩:=
    prefixProgram_correct N cbase Cpoly initial hpc hn hcb supportC wc
  have countU : u.indices 16=N := by simpa only [if_neg hC,←hN] using out.count
  have upperMemory (x : ℕ) (hx : cbase+2*N ≤ x) : u.memory x=initial.memory x :=
    (out.memory x (Or.inr (by rw [countU];exact hx))).trans (congrFun (run_memory saveAssignments initial) x)
  have lowerMemory (x : ℕ) (hx : x<cbase) : u.memory x=initial.memory x :=
    (out.memory x (Or.inl hx)).trans (congrFun (run_memory saveAssignments initial) x)
  have aU (i : ℕ) (hi : i < cap) : readComplex u.memory rbase i=a.coeff i := by
    rw [read_above initial u (cbase+2*N) rbase i upperMemory hSep]
    exact wa i hi
  have bU (i : ℕ) (hi : i < cap) : readComplex u.memory (rbase+2*cap) i=b.coeff i := by
    rw [read_above initial u (cbase+2*N) (rbase+2*cap) i upperMemory (by omega)]
    exact wb i hi
  obtain ⟨v,ev,sv,v0,v1,vc,va,vk,vf,vb,vl,ca,cb,vm,vi,vr⟩:=
    tailProgram_correct cap cbase rbase frontier a b Cpoly.leadingCoeff {u with pc:=0} rfl uz ut
      (uc.trans hcb) (ur.trans hrb) (uk.trans hcap) (uf.trans hfront)
      (Polynomial.leadingCoeff_ne_zero.mpr hC) out.leading ha hb aU bU
  have whole:=sequence_execute prefixProgram tailProgram tp (36*cap+29) initial u v ep sp ev sv
  refine ⟨tp+1+(36*cap+29),relocateState prefixProgram.length v,whole.1,whole.2,
    v0.trans out.input_count,v1.trans out.degree,vc,va,vk,vf,vb,vl,?_,ca,cb,out.monic hC,?_,?_,?_,by omega⟩
  · intro i hi
    change readComplex v.memory cbase i=(scaledPolynomial Cpoly Cpoly.leadingCoeff).coeff i
    rw [read_below u v rbase cbase i (by intro x hx;exact vm x (Or.inl hx)) (by omega)]
    exact out.coefficients i (by rw [countU];exact hi)
  · intro x hc hr
    change v.memory x=initial.memory x
    apply (vm x hr).trans
    rcases hc with h|h
    · exact lowerMemory x h
    · exact upperMemory x h
  · intro i hi
    exact (vi i hi).trans (ui i hi)
  · intro i hi
    exact (vr i (by omega)).trans (ureal i hi)

end NLAPolynomialFullGcdMonicResultExecution
end
