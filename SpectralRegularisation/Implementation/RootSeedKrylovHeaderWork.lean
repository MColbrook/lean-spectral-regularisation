module

public import SpectralRegularisation.Implementation.RootSeedKrylovHeaderStateWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

structure HeaderOutput (initial f : MachineState) : Prop where
  cache : Cache initial f
  counter : f.indices 60006=0
  words : ∀j < initial.indices 0,
    NLAPolynomialDegree.readComplex f.memory (initial.indices 18) j=if j=0 then 1 else 0
  outside : SpanFrame initial f (initial.indices 18) (initial.indices 0)
  indices : ∀i, 60100 ≤ i → f.indices i=initial.indices i
  reals : ∀r, 10 ≤ r → f.registers r=initial.registers r

theorem header_runs (s : MachineState) (hpc : s.pc=0) (hN : 1 ≤ s.indices 0) :
    ∃f, StageRuns headerSources s (6*s.indices 0+24) f ∧ HeaderOutput s f := by
  let c:=run captureAssignments s
  have hc : Cache s c:=capture_cache s
  obtain ⟨heC,hhC,hpcC⟩:=capture_execute s hpc
  let a:=fillSetupState {c with pc:=0}
  obtain ⟨heA,hhA⟩:=fillSetup_execute {c with pc:=0} rfl
  have ha : Cache s a:=fillSetup_cache (hc.pc_transfer 0)
  obtain ⟨h0,h16,hvalue⟩:=fillSetup_values (hc.pc_transfer 0)
  obtain ⟨z,heZ,hhZ,hpcZ,hwZ,hmZ,hiZ,hrZ,h0Z,h16Z,h1Z,h3Z⟩:=
    NLAComplexConstantFill.fillProgram_correct (s.indices 0) (s.indices 18) 0
      {a with pc:=0} rfl h0 h16 hvalue
  have hz : Cache s z:=ha.preserved (fun i hi => hiZ i (by unfold cacheIndex at hi;omega))
  let o:=firstOneState {z with pc:=0}
  obtain ⟨heO,hhO⟩:=firstOne_execute {z with pc:=0} rfl
  have hWords:=firstOne_words (s.indices 0) (s.indices 18) {z with pc:=0} hz.xbase hwZ
  have hNil : StageRuns [] {o with pc:=0} 0 {o with pc:=0}:=⟨rfl,rfl,rfl⟩
  have h4:=prepend_runs heO hhO hNil
  have h3:=prepend_runs heZ hhZ h4
  have h2:=prepend_runs heA hhA h3
  have h1:=prepend_runs heC hhC h2
  let f:=shiftedFinal headerSources {o with pc:=0}
  have he : StageRuns headerSources s (6*s.indices 0+24) f := by
    convert h1 using 1 <;> dsimp [headerSources,f,shiftedFinal] <;> ring
  have hf:=shiftedFinal_fields headerSources {o with pc:=0}
  have hA:=fillSetup_frame {c with pc:=0}
  have hO:=firstOne_frame {z with pc:=0}
  refine ⟨f,he,?_⟩
  constructor
  · exact hz.preserved (fun i _ => congrFun hf.2.2 i)
  · exact (congrFun hf.2.2 60006).trans ((hiZ 60006 (by omega)).trans
      ((hA.2.1 60006 (by omega)).trans (capture_counter s)))
  · intro j hj
    exact (congrArg (fun m => NLAPolynomialDegree.readComplex m (s.indices 18) j) hf.1).trans
      (hWords j hj)
  · intro addr haddr
    have hne : addr ≠ z.indices 60004 := by rw [hz.xbase];omega
    exact (congrFun hf.1 addr).trans ((hO.1 addr hne).trans
      ((hmZ addr haddr).trans (congrFun hA.1 addr)))
  · intro i hi
    exact (congrFun hf.2.2 i).trans ((hiZ i (by omega)).trans
      ((hA.2.1 i (by omega)).trans (capture_high s i hi)))
  · intro r hr
    exact (congrFun hf.2.1 r).trans ((hO.2.2 r (by omega)).trans
      ((congrFun hrZ r).trans (hA.2.2 r hr)))

end NLARootSeedKrylovMachine
end
