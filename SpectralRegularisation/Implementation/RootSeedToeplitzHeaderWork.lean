module

public import SpectralRegularisation.Implementation.RootSeedToeplitzMemoryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedToeplitzMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages NLARootSeedKrylovMachine

structure HeaderOutput (initial f : MachineState) : Prop where
  cache : Cache initial f
  counter : f.indices 66006=0
  zero : ∀i < initial.indices 0*initial.indices 0,
    NLAPolynomialDegree.readComplex f.memory (initial.indices 16) i=0
  outside : SpanFrame initial f (initial.indices 16) (initial.indices 0*initial.indices 0)
  indices : ∀i,66100 ≤ i → f.indices i=initial.indices i
  reals : ∀r,10 ≤ r → f.registers r=initial.registers r

theorem header_runs (s : MachineState) (hpc : s.pc=0) :
    ∃t f, StageRuns headerSources s t f ∧ t ≤ 6*(s.indices 0*s.indices 0)+18 ∧ HeaderOutput s f :=by
  let c:=run captureAssignments s
  obtain ⟨heC,hhC,hpcC⟩:=program_correct captureAssignments s hpc
  have hc : Cache s c:=capture_cache s
  let a:=fillSetupState {c with pc:=0}
  obtain ⟨heA,hhA⟩:=fillSetup_execute {c with pc:=0} rfl
  obtain ⟨hmA,hfA,h0A,h16A,hrA⟩:=fillSetup_fields {c with pc:=0}
  have ha : Cache s a:=(hc.pc_transfer 0).kernel hfA
  have h0 : a.indices 0=s.indices 0*s.indices 0:=by
    simpa only [hc.count] using h0A
  have h16 : a.indices 16=s.indices 16:=by
    simpa only [hc.target,hc.zero,Nat.add_zero] using h16A
  obtain ⟨z,heZ,hhZ,hwZ,hmZ,hfZ⟩:=zero_kernel (s.indices 0*s.indices 0) (s.indices 16)
    {a with pc:=0} rfl h0 h16 hrA
  have hz : Cache s z:=(ha.pc_transfer 0).kernel hfZ
  have hNil : StageRuns [] {z with pc:=0} 0 {z with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h3:=prepend_runs heZ hhZ hNil
  have h2:=prepend_runs heA hhA h3
  have h1:=prepend_runs heC hhC h2
  let t:=7+1+4+1+(6*(s.indices 0*s.indices 0)+4)+1
  let f:=shiftedFinal headerSources {z with pc:=0}
  have hr : StageRuns headerSources s t f :=by
    convert h1 using 1 <;> dsimp [headerSources,t,f,shiftedFinal,captureProgram,captureAssignments] <;> ring
  have hEnd:=shiftedFinal_fields headerSources {z with pc:=0}
  have hCounter : z.indices 66006=0:=(hfZ.indices 66006 (by decide)).trans
    ((hfA.indices 66006 (by decide)).trans (capture_counter s))
  refine ⟨t,f,hr,by dsimp [t];omega,?_⟩
  constructor
  · exact hz.preserved (fun i _ _ => congrFun hEnd.2.2 i)
  · exact (congrFun hEnd.2.2 _).trans hCounter
  · intro i hi
    rw [hEnd.1]
    exact hwZ i hi
  · intro addr hAddr
    exact (congrFun hEnd.1 addr).trans ((hmZ addr hAddr).trans
      ((congrFun hmA addr).trans (congrFun (run_memory captureAssignments s) addr)))
  · intro i hi
    exact (congrFun hEnd.2.2 i).trans ((hfZ.indices i (by omega)).trans
      ((hfA.indices i (by omega)).trans (setters_high captureAssignments (by simp) s i hi)))
  · intro r hr
    exact (congrFun hEnd.2.1 r).trans ((hfZ.reals r hr).trans
      ((hfA.reals r hr).trans (congrFun (run_reals captureAssignments s) r)))

end NLARootSeedToeplitzMachine
end
