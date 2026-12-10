module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicResultRowsWork

@[expose] public section

/-! Complete actual two-row scalar normalization and return, including all
metadata moves and transfers. It preserves the already normalized gcd array
whenever that array precedes the two stored rows. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdMonicResultTail
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn NLAPolynomialFullGcdMonicResultProgram
open NLAPolynomialFullGcdMonicResultRows NLAComplexPolynomialScale

theorem read_above (s v : MachineState) (edge base i : ℕ)
    (h : ∀ x, edge ≤ x → v.memory x=s.memory x) (hb : edge ≤ base) :
    readComplex v.memory base i=readComplex s.memory base i := by
  unfold readComplex
  rw [h (base+2*i) (by omega),h (base+2*i+1) (by omega)]

theorem read_below (s v : MachineState) (edge base i : ℕ)
    (h : ∀ x, x < edge → v.memory x=s.memory x) (hb : base+2*i+1 < edge) :
    readComplex v.memory base i=readComplex s.memory base i := by
  unfold readComplex
  rw [h (base+2*i) (by omega),h (base+2*i+1) hb]

def tailProgram : Program := sequence (rowProgram false)
  (sequence (rowProgram true) (program returnAssignments))

theorem tailProgram_correct (cap cbase rbase frontier : ℕ) (a b : Polynomial ℂ) (c : ℂ)
    (initial : MachineState) (hpc : initial.pc=0)
    (hz : initial.indices 16010=0) (ht : initial.indices 16011=2)
    (hcb : initial.indices 16001=cbase) (hrb : initial.indices 16002=rbase)
    (hcap : initial.indices 16003=cap) (hfront : initial.indices 16004=frontier)
    (hc : c≠0) (hinput : leadingValue initial=c)
    (ha : a.degree < (cap : WithBot ℕ)) (hb : b.degree < (cap : WithBot ℕ))
    (wa : ∀ i < cap, readComplex initial.memory rbase i=a.coeff i)
    (wb : ∀ i < cap, readComplex initial.memory (rbase+2*cap) i=b.coeff i) :
    ∃ final, execute tailProgram (36*cap+29) initial=some final ∧ Halted tailProgram final ∧
      final.indices 0=initial.indices 0 ∧ final.indices 1=initial.indices 1 ∧
      final.indices 15=cbase ∧ final.indices 16=rbase ∧ final.indices 17=cap ∧
      final.indices 18=frontier ∧ final.indices 19=rbase+2*cap ∧ leadingValue final=c ∧
      (∀ i < cap, readComplex final.memory rbase i=(scaledPolynomial a c).coeff i) ∧
      (∀ i < cap, readComplex final.memory (rbase+2*cap) i=(scaledPolynomial b c).coeff i) ∧
      (∀ x, x < rbase ∨ rbase+4*cap ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 16020 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨u,eu,su,bu,nu,cu,ua,mu,iu,ru,u0,u1⟩:=rowProgram_correct false cap rbase a c initial hpc hz ht hcap
    (by simpa using hrb) hinput hc ha wa
  have ui (i : ℕ) (hi : 16000 ≤ i) (h12 : i≠16012) : u.indices i=initial.indices i :=
    iu i (by omega) (by omega) (by omega) h12
  have wbU (i : ℕ) (hi : i < cap) : readComplex u.memory (rbase+2*cap) i=b.coeff i := by
    rw [read_above initial u (rbase+2*cap) (rbase+2*cap) i (by intro x hx;exact mu x (Or.inr hx)) (by omega)]
    exact wb i hi
  obtain ⟨v,ev,sv,bv,nv,cv,vb,mv,iv,rv,v0,v1⟩:=rowProgram_correct true cap (rbase+2*cap) b c {u with pc:=0} rfl
    ((ui 16010 (by decide) (by decide)).trans hz) ((ui 16011 (by decide) (by decide)).trans ht)
    ((ui 16003 (by decide) (by decide)).trans hcap)
    (by change u.indices 16002+2*cap=rbase+2*cap;rw [ui 16002 (by decide) (by decide),hrb]) cu hc hb wbU
  have vi (i : ℕ) (hi : 16000 ≤ i) (h12 : i≠16012) : v.indices i=initial.indices i :=
    (iv i (by omega) (by omega) (by omega) h12).trans (ui i hi h12)
  let out:=run returnAssignments {v with pc:=0}
  obtain ⟨er,sr,_⟩:=program_correct returnAssignments {v with pc:=0} rfl
  have inner:=sequence_execute (rowProgram true) (program returnAssignments) (18*cap+11) 6
    {u with pc:=0} v out ev sv er sr
  have whole:=sequence_execute (rowProgram false) (sequence (rowProgram true) (program returnAssignments))
    (18*cap+10) (18*cap+11+1+6) initial u (relocateState (rowProgram true).length out) eu su inner.1 inner.2
  obtain ⟨oc,oa,on,of,ob⟩:=return_values {v with pc:=0}
    ((vi 16010 (by decide) (by decide)).trans hz) ((vi 16011 (by decide) (by decide)).trans ht)
  have oi (i : ℕ) (h15 : i≠15) (h16 : i≠16) (h17 : i≠17) (h18 : i≠18) (h19 : i≠19) :
      out.indices i=v.indices i := by
    apply run_index_outside
    simp [returnAssignments,destination]
    omega
  refine ⟨_,?_,whole.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have clock : (18*cap+10)+1+(18*cap+11+1+6)=36*cap+29 := by omega
    simpa only [tailProgram,clock] using whole.1
  · exact (oi 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (v0.trans u0)
  · exact (oi 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (v1.trans u1)
  · exact oc.trans ((vi 16001 (by decide) (by decide)).trans hcb)
  · exact oa.trans ((vi 16002 (by decide) (by decide)).trans hrb)
  · exact on.trans ((vi 16003 (by decide) (by decide)).trans hcap)
  · exact of.trans ((vi 16004 (by decide) (by decide)).trans hfront)
  · change out.indices 19=rbase+2*cap
    simpa only [vi 16002 (by decide) (by decide),vi 16003 (by decide) (by decide),hrb,hcap] using ob
  · change leadingValue out=c
    simpa only [out,leadingValue,run_reals] using cv
  · intro i hi
    change readComplex out.memory rbase i=(scaledPolynomial a c).coeff i
    rw [show out.memory=v.memory from run_memory returnAssignments {v with pc:=0}]
    rw [read_below u v (rbase+2*cap) rbase i (by intro x hx;exact mv x (Or.inl hx)) (by omega)]
    exact ua i hi
  · change ∀ i < cap,readComplex out.memory (rbase+2*cap) i=(scaledPolynomial b c).coeff i
    simpa only [out,run_memory] using vb
  · intro x hx
    change out.memory x=initial.memory x
    rw [run_memory]
    exact (mv x (by omega)).trans (mu x (by omega))
  · intro i hi
    exact (oi i (by omega) (by omega) (by omega) (by omega) (by omega)).trans (vi i (by omega) (by omega))
  · intro i hi
    change out.registers i=initial.registers i
    rw [run_reals]
    exact (rv i hi).trans (ru i hi)

end NLAPolynomialFullGcdMonicResultTail
end
