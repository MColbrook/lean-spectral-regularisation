module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontSetupWork

@[expose] public section

/-! The two ordinary coefficient copies of the actual HGCD frontend.
The sources may overlap each other; both lie before the fresh arena. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
namespace NLAPolynomialHalfGcdRawFrontCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial
open NLAPolynomialDegree NLAPolynomialPadCopy NLANewtonReciprocal
open NLAPolynomialHalfGcdRawFrontProgram NLAPolynomialHalfGcdRawFrontSetup

theorem copy_execution (radix b next P source out : ℕ) (p : Polynomial ℂ)
    (hb : b < 10) (hBlock : block radix b = call radix b next padCopyProgram)
    (s : MachineState) (hpc : s.pc = address radix b)
    (hP : s.indices 0 = P) (hm : s.indices 1 = P)
    (hSource : s.indices 16 = source) (hOut : s.indices 17 = out)
    (hSep : source+2*P ≤ out)
    (hWords : ∀ i < P, readComplex s.memory source i = p.coeff i) :
    ∃ ticks final, execute (frontendProgram radix) ticks s = some final ∧
      final.pc = address radix next ∧
      (∀ i < P, readComplex final.memory out i = p.coeff i) ∧
      (∀ x, x < out ∨ out+2*P ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 34 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) ∧ ticks ≤ 19*P+28 := by
  obtain ⟨ticks,v,he,hh,_,output,cost⟩ := padCopyProgram_correct P P source out p le_rfl
    (Or.inr (Or.inr hSep)) {s with pc := 0} rfl hP hm hSource hOut hWords
  refine ⟨ticks+1,callResult radix b next v,
    execute_call radix b next padCopyProgram hb hBlock s v hpc ticks he hh,rfl,?_,output.memory,
    output.indices,output.registers,by omega⟩
  intro i hi
  exact (output.coefficients i hi).trans (truncate_coeff_below P p i hi)

theorem copy_prefix (radix N M sourceF sourceG arena : ℕ) (f g : Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 2000 = N) (hM : initial.indices 2001 = M)
    (hF : initial.indices 2002 = sourceF) (hG : initial.indices 2003 = sourceG)
    (hA : initial.indices 2004 = arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N, readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory sourceG i = g.coeff i) :
    ∃ ticks ready, execute (frontendProgram radix) ticks initial = some ready ∧
      ready.pc = address radix 4 ∧
      (∀ i < N, readComplex ready.memory arena i = f.coeff i) ∧
      (∀ i < M, readComplex ready.memory (arena+2*N) i = g.coeff i) ∧
      (∀ x, x < arena ∨ arena+2*(N+M) ≤ x → ready.memory x = initial.memory x) ∧
      (∀ i, 34 ≤ i → ready.indices i = (run initialAssignments initial).indices i) ∧
      (∀ i, 1 ≤ i → ready.registers i = initial.registers i) ∧ ticks ≤ 19*(N+M)+73 := by
  let first := prepared radix 0 1 initialAssignments initial
  have firstPC : first.pc = address radix 1 := rfl
  have ep : execute (frontendProgram radix) 12 initial = some first := by
    exact
      setup_execution radix 0 1 initialAssignments (by decide) rfl initial (by simpa [address] using hpc)
  obtain ⟨n0,m0,f0,g0,a0,z0,one0,two0,sum0,double0,front0,out0,count0,count1,src0,dst0⟩ := initial_values {initial with pc := 0}
  have first0 : first.indices 0 = N := count0.trans hN
  have first1 : first.indices 1 = N := count1.trans hN
  have first16 : first.indices 16 = sourceF := src0.trans hF
  have first17 : first.indices 17 = arena := dst0.trans hA
  have firstMem : first.memory = initial.memory := prepared_memory _ _ _ _ _
  obtain ⟨ta,a,ea,pca,fa,ma,ia,ra,ca⟩ := copy_execution radix 1 2 N sourceF arena f
    (by decide) rfl first firstPC first0 first1 first16 first17 hFBefore
    (by simpa only [firstMem] using hFWords)
  have highA (i : ℕ) (hi : 34 ≤ i) : a.indices i = first.indices i := ia i hi
  have zeroA : a.indices 2005 = 0 := (highA _ (by decide)).trans z0
  let second := prepared radix 2 3 secondCopyAssignments a
  have es : execute (frontendProgram radix) 5 a = some second := by
    exact
      setup_execution radix 2 3 secondCopyAssignments (by decide) rfl a pca
  obtain ⟨countS,countS',srcS,dstS⟩ := secondCopy_values {a with pc := 0} zeroA
  have highS (i : ℕ) (hi : 34 ≤ i) : second.indices i = a.indices i := by
    apply prepared_index
    simp [secondCopyAssignments,destination]
    omega
  have second0 : second.indices 0 = M := countS.trans ((highA _ (by decide)).trans (m0.trans hM))
  have second1 : second.indices 1 = M := countS'.trans ((highA _ (by decide)).trans (m0.trans hM))
  have second16 : second.indices 16 = sourceG := srcS.trans ((highA _ (by decide)).trans (g0.trans hG))
  have second17 : second.indices 17 = arena+2*N := by
    have firstOut : first.indices 2011 = arena+2*N := by
      change (run initialAssignments {initial with pc := 0}).indices 2011 = _
      simpa only [hA,hN] using out0
    exact dstS.trans ((highA _ (by decide)).trans firstOut)
  have secondMem : second.memory = a.memory := prepared_memory _ _ _ _ _
  have secondWords : ∀ i < M,readComplex second.memory sourceG i = g.coeff i := by
    intro i hi
    rw [secondMem]
    apply Eq.trans (readComplex_congr _ _ (ma _ (Or.inl (by omega))) (ma _ (Or.inl (by omega))))
    simpa only [firstMem] using hGWords i hi
  obtain ⟨tb,b,eb,pcb,gb,mb,ib,rb,cb⟩ := copy_execution radix 3 4 M sourceG (arena+2*N) g
    (by decide) rfl second rfl second0 second1 second16 second17 (by omega) secondWords
  have firstWords : ∀ i < N,readComplex b.memory arena i = f.coeff i := by
    intro i hi
    apply Eq.trans (readComplex_congr _ _ (mb _ (Or.inl (by omega))) (mb _ (Or.inl (by omega))))
    simpa only [secondMem] using fa i hi
  have memory : ∀ x,x < arena ∨ arena+2*(N+M) ≤ x → b.memory x = initial.memory x := by
    intro x hx
    rw [mb x (by omega),secondMem,ma x (by omega),firstMem]
  have highB (i : ℕ) (hi : 34 ≤ i) : b.indices i = (run initialAssignments initial).indices i := by
    exact (ib i hi).trans ((highS i hi).trans (highA i hi))
  have regsB (i : ℕ) (hi : 1 ≤ i) : b.registers i = initial.registers i := by
    rw [rb i hi,show second.registers = a.registers from prepared_registers _ _ _ _ _,ra i hi]
    exact congrFun (prepared_registers _ _ _ _ _) i
  have epa := NLAScalarTrialSelector.execute_trans _ 12 ta initial first a ep ea
  have epas := NLAScalarTrialSelector.execute_trans _ (12+ta) 5 initial a second epa es
  have all := NLAScalarTrialSelector.execute_trans _ (12+ta+5) tb initial second b epas eb
  exact ⟨12+ta+5+tb,b,all,pcb,firstWords,gb,memory,highB,regsB,by omega⟩

end NLAPolynomialHalfGcdRawFrontCopy
end
