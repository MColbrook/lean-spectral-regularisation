module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontCopyWork

@[expose] public section

/-! Raw copies and actual two-polynomial degree discovery. No normalized
count, degree table or prepared execution trace is an input. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
namespace NLAPolynomialHalfGcdRawFrontScan
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial
open NLAPolynomialDegree NLAPolynomialHalfGcdRawFrontProgram
open NLAPolynomialHalfGcdRawFrontSetup NLAPolynomialHalfGcdRawFrontCopy
open NLAResultantScalarFactorMachine (word)

structure Scanned (radix N M arena : ℕ) (f g : Polynomial ℂ)
    (initial final : MachineState) : Prop where
  pc : final.pc = address radix 6
  first_count : final.indices 1500 = f.natDegree+1
  second_count : final.indices 1501 = if g = 0 then 0 else g.natDegree+1
  first_bound : final.indices 1500 ≤ N
  second_bound : final.indices 1501 ≤ M
  count_order : final.indices 1501 ≤ final.indices 1500
  first_pointer : final.indices 1502 = 0
  second_pointer : final.indices 1503 = 2*N
  arena_base : final.indices 1600 = arena
  frontier : final.indices 1601 = 2*(N+M)
  first_words : ∀ i < N,readComplex final.memory arena i = f.coeff i
  second_words : ∀ i < M,readComplex final.memory (arena+2*N) i = g.coeff i
  memory : ∀ x,x < arena ∨ arena+2*(N+M) ≤ x → final.memory x = initial.memory x
  high_indices : ∀ i,2000 ≤ i → final.indices i = (run initialAssignments initial).indices i
  high_registers : ∀ i,40 ≤ i → final.registers i = initial.registers i
  weight : word final 32 33 = 1
  first_leading : word final 34 35 = f.leadingCoeff
  unused : word final 36 37 = 0
  second_leading : word final 38 39 = g.leadingCoeff

theorem scan_prefix (radix N M sourceF sourceG arena : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 2000 = N) (hM : initial.indices 2001 = M)
    (hF : initial.indices 2002 = sourceF) (hG : initial.indices 2003 = sourceG)
    (hA : initial.indices 2004 = arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i = g.coeff i) :
    ∃ ticks final,execute (frontendProgram radix) ticks initial = some final ∧
      Scanned radix N M arena f g initial final ∧ ticks ≤ 31*(N+M)+160 := by
  obtain ⟨tc,c,ec,pcc,fc,gc,mc,ic,rc,cc⟩ :=
    copy_prefix radix N M sourceF sourceG arena f g initial hpc hN hM hF hG hA
      hFBefore hGBefore hFWords hGWords
  obtain ⟨n0,m0,_,_,a0,z0,_,_,_,double0,front0,_,_,_,_,_⟩ := initial_values initial
  have zeroC : c.indices 2005 = 0 := (ic _ (by decide)).trans z0
  let s := prepared radix 4 5 nodeAssignments c
  have es : execute (frontendProgram radix) 8 c = some s :=
    setup_execution radix 4 5 nodeAssignments (by decide) rfl c pcc
  obtain ⟨ns,ms,fs,gs,as,fronts,_⟩ := node_values {c with pc := 0} zeroC
  have nS : s.indices 1500 = N := ns.trans ((ic _ (by decide)).trans (n0.trans hN))
  have mS : s.indices 1501 = M := ms.trans ((ic _ (by decide)).trans (m0.trans hM))
  have fS : s.indices 1502 = 0 := fs
  have gS : s.indices 1503 = 2*N := gs.trans ((ic _ (by decide)).trans (by simpa only [hN] using double0))
  have aS : s.indices 1600 = arena := as.trans ((ic _ (by decide)).trans (a0.trans hA))
  have frontS : s.indices 1601 = 2*(N+M) := fronts.trans ((ic _ (by decide)).trans (by simpa only [hN,hM] using front0))
  have memoryS : s.memory = c.memory := prepared_memory _ _ _ _ _
  have fwS : ∀ i < N,readComplex s.memory (s.indices 1600+s.indices 1502) i = f.coeff i := by
    simpa only [memoryS,aS,fS,Nat.add_zero] using fc
  have gwS : ∀ i < M,readComplex s.memory (s.indices 1600+s.indices 1503) i = g.coeff i := by
    simpa only [memoryS,aS,gS] using gc
  obtain ⟨td,d,ed,hd,_,nf,ng,bf,bg,order,ptrF,ptrG,_,_,_,weight,leadingF,unused,leadingG,md,id,rd,cd⟩ :=
    NLAPolynomialHalfGcdNodeStart.startProgram_correct N M f g hf hg hNonzero hOrder
      {s with pc := 0} rfl nS mS fwS gwS
  let final := callResult radix 5 6 d
  have eD : execute (frontendProgram radix) (td+1) s = some final :=
    execute_call radix 5 6 NLAPolynomialHalfGcdNodeStart.startProgram (by decide) rfl s d rfl td ed hd
  have memD : final.memory = c.memory := md.trans memoryS
  have keepIndex (i : ℕ) (hi : 1531 ≤ i) (h50 : i ≠ 1550) (h51 : i ≠ 1551)
      (hArgs : ∀ a ∈ nodeAssignments,i ≠ destination a) : final.indices i = c.indices i := by
    exact (id i hi h50 h51).trans (prepared_index radix 4 5 nodeAssignments c i hArgs)
  have aD : final.indices 1600 = arena := by
    exact (id _ (by decide) (by decide) (by decide)).trans aS
  have frontD : final.indices 1601 = 2*(N+M) := by
    exact (id _ (by decide) (by decide) (by decide)).trans frontS
  have indexD (i : ℕ) (hi : 2000 ≤ i) : final.indices i = (run initialAssignments initial).indices i := by
    apply Eq.trans (keepIndex i (by omega) (by omega) (by omega) ?_) (ic i (by omega))
    simp [nodeAssignments,destination]
    omega
  have regD (i : ℕ) (hi : 40 ≤ i) : final.registers i = initial.registers i := by
    rw [show final.registers i = s.registers i from rd i hi,
      show s.registers = c.registers from prepared_registers _ _ _ _ _]
    exact rc i (by omega)
  have result : Scanned radix N M arena f g initial final := {
    pc := rfl,first_count := nf,second_count := ng,first_bound := bf,second_bound := bg,count_order := order,
    first_pointer := ptrF.trans fS,second_pointer := ptrG.trans gS,arena_base := aD,frontier := frontD,
    first_words := by simpa only [memD] using fc,
    second_words := by simpa only [memD] using gc,
    memory := by intro x hx;rw [memD];exact mc x hx,
    high_indices := indexD,high_registers := regD,weight := weight,first_leading := leadingF,
    unused := unused,second_leading := leadingG }
  have ecs := NLAScalarTrialSelector.execute_trans _ tc 8 initial c s ec es
  have all := NLAScalarTrialSelector.execute_trans _ (tc+8) (td+1) initial s final ecs eD
  exact ⟨tc+8+(td+1),final,all,result,by omega⟩

end NLAPolynomialHalfGcdRawFrontScan
end
