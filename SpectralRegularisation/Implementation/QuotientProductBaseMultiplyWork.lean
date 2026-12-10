module

public import SpectralRegularisation.Implementation.QuotientProductBaseDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBaseMultiply
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientProductBaseProgram NLAQuotientProductBaseCalls
open NLAQuotientProductBaseCached NLAQuotientProductBaseData
open NLAQuotientFFTCoefficientCodec

theorem multiply_phase (N a b output temp : ℕ) (initial : MachineState)
    (hp : initial.pc=address 0) (hN : 0<N)
    (hCount : initial.indices 71000=N) (ha : initial.indices 71001=a)
    (hb : initial.indices 71002=b) (ho : initial.indices 71003=output) (htemp : initial.indices 71004=temp)
    (hA : a+2*N ≤ output) (hB : b+2*N ≤ output) (hTemp : output+4*N ≤ temp) :
    ∃ticks final,execute baseProgram ticks initial=some final ∧ final.pc=address 2 ∧
      Cached N a b output temp final ∧ Window N a b temp (2*N-1) initial final ∧
      ticks ≤ NLAToomRootExecution.rootClock 2 N+23 := by
  let ready:=prepared 0 1 setupAssignments initial
  have hs:=setup_cached N a b output temp {initial with pc:=0} hCount ha hb ho htemp
  have hcReady : Cached N a b output temp ready :=
    cached_transfer _ _ _ _ _ _ _ hs.1 (fun _ _=>rfl)
  have hData : ready.indices 0=N ∧ ready.indices 1=N ∧ ready.indices 15=a ∧ ready.indices 16=b ∧
      ready.indices 17=temp ∧ ready.indices 18=temp+4*N := hs.2
  let p:=prefixPolynomial N (readComplex initial.memory a)
  let q:=prefixPolynomial N (readComplex initial.memory b)
  have hP : ∀i,i<N → readComplex ready.memory a i=p.coeff i := by
    intro i hi
    rw [show ready.memory=initial.memory from prepared_memory 0 1 setupAssignments initial]
    simp only [p,prefixPolynomial_coeff,if_pos hi]
  have hQ : ∀i,i<N → readComplex ready.memory b i=q.coeff i := by
    intro i hi
    rw [show ready.memory=initial.memory from prepared_memory 0 1 setupAssignments initial]
    simp only [q,prefixPolynomial_coeff,if_pos hi]
  obtain ⟨ticks,z,he,hh,_hzpc,hv,hf,hi,hr,hclock⟩:=
    NLAToomRootExecution.root_execution 2 N a b temp (by decide) hN p q
      (prefixPolynomial_degree N _) (prefixPolynomial_degree N _)
      (Or.inl (by omega)) (Or.inl (by omega)) {ready with pc:=0} rfl
      hData.1 hData.2.2.1 hData.2.2.2.1 hData.2.2.2.2.1 hData.2.2.2.2.2 hP hQ
  let final:=callResult 1 2 z
  have hFinalMemory : final.memory=z.memory := callResult_memory 1 2 z
  have hFinalIndices : final.indices=z.indices := callResult_indices 1 2 z
  have hFinalReals : final.registers=z.registers := callResult_reals 1 2 z
  have eReady : execute baseProgram 22 initial=some ready :=
    setup_execution 0 1 setupAssignments (by decide) rfl initial hp
  have eMul : execute baseProgram (ticks+1) ready=some final :=
    execute_call 1 2 (NLAToomRootProgram.rootProgram 2) (by decide) rfl ready z rfl ticks he hh
  have hEnd : temp+4*N+NLAToomRootExecution.scratchWords 2 N=temp+138*N := by
    unfold NLAToomRootExecution.scratchWords
    ring
  refine ⟨22+(ticks+1),final,?_,rfl,?_,?_,by omega⟩
  · rw [execute_add,eReady,Option.bind_some,eMul]
  · exact cached_transfer _ _ _ _ _ ready final hcReady
      (fun i hii=>(congrFun hFinalIndices i).trans (hi i (by omega)))
  · refine ⟨?_,?_,?_,?_⟩
    · intro i hii
      rw [hFinalMemory]
      simpa only [p,q,inputProduct] using hv i hii
    · intro x hx
      rw [hFinalMemory]
      have hfx:=hf x (by simpa only [hEnd] using hx)
      exact hfx.trans (congrFun (prepared_memory 0 1 setupAssignments initial) x)
    · intro i hii
      rw [hFinalIndices,hi i (by omega),prepared_indices]
      exact assignments_high setupAssignments (Or.inl rfl) initial i hii
    · intro i hii
      rw [hFinalReals]
      exact (hr i hii).trans (congrFun (prepared_reals 0 1 setupAssignments initial) i)

end NLAQuotientProductBaseMultiply
