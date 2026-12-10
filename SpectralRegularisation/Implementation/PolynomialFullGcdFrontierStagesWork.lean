module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterStagesWork

@[expose] public section

/-! Exact physical allocation metadata for the SAME radix4/power2 GCD code.
The helpers accept local actual stage traces only to retain their metadata;
the eventual ordinary-input endpoint constructs every such trace internally.
Halted-trace uniqueness identifies these with the existing checked semantic
stage witnesses. No old program, proof or object is changed.
Attribution: copied continuation/positive sequencing from lemma_scope's
frozen Outer72 sources, zero repeated credit for those execution arguments. -/
noncomputable section
set_option autoImplicit false
namespace NLAPolynomialFullGcdFrontierStages
open DeterministicSpectralRegularisation Polynomial NLANaturalIndexCode NLAPolynomialDegree
  NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
  NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterProbeInvariant
  NLAPolynomialFullGcdOuterProgram NLAPolynomialFullGcdOuterArguments
  NLAPolynomialFullGcdOuterContinue NLAPolynomialFullGcdOuterJoin
  NLAPolynomialHalfGcdRawFrontAllocation NLAPolynomialFullGcdNonbaseMemory
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialTransformScalarWriter (TransformWords)

def halfEnd (N M P arena : ℕ) : ℕ := arena+2*(N+M)+50000*P^2+1139*P

def continuationEnd (N M arena : ℕ) (f g : Polynomial ℂ) : ℕ :=
  let P:=f.natDegree+1
  let C:=(halfPair f g).1
  let D:=(halfPair f g).2
  let CN:=C.natDegree+1
  let DN:=D.natDegree+1
  let Q:=NLATruncatedReciprocalMachine.workCapacity DN (CN-D.natDegree)
  halfEnd N M P arena+4*DN+2*CN+278*Q+2+
    14*(N+M+Q)+8*(272*(N+M+Q))+8*(N+M)

theorem probe_frontier (size cut : ℕ)
    (originalF originalG f g : Polynomial ℂ) (initial final : MachineState) (ticks : ℕ)
    (hpc : initial.pc=0) (h : LoopInvariant originalF originalG size cut f g initial)
    (hRun : execute (NLAPolynomialFullGcdOuterProbe.probeProgram 2) ticks initial=some final)
    (hHalt : Halted (NLAPolynomialFullGcdOuterProbe.probeProgram 2) final) :
    final.indices 15014=halfEnd (initial.indices 15010) (initial.indices 15011)
      (f.natDegree+1) (initial.indices 15014) := by
  obtain ⟨tp,v,ep,hp,cCount,cBound,cBase,flag,flagBound,front,tPos,tLE,tBefore,
      cWords,tWords,tSupport,halfWeight,globalEq,mem,ix,re,cost⟩:=
    NLAPolynomialFullGcdOuterProbe.probeProgram_correct 2 (initial.indices 15010) (initial.indices 15011)
      (initial.indices 15012) (initial.indices 15013) (initial.indices 15014) (by decide) f g
      h.degree_f h.degree_g h.nonzero h.degree_order initial hpc h.zero rfl rfl rfl rfl rfl
      h.f_before h.g_before h.f_words h.g_words
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ ep hRun hp hHalt).2
  rw [←same,front]
  norm_num only [halfEnd,allocatedBound]
  ring

theorem continuation_frontier (size cut : ℕ)
    (originalF originalG f g : Polynomial ℂ) (initial final : MachineState) (ticks : ℕ)
    (hpc : initial.pc=0) (h : LoopInvariant originalF originalG size cut f g initial)
    (hD : (halfPair f g).2≠0)
    (hRun : execute (continueProgram 2) ticks initial=some final)
    (hHalt : Halted (continueProgram 2) final) :
    final.indices 15014=continuationEnd (initial.indices 15010) (initial.indices 15011)
      (initial.indices 15014) f g := by
  let power : ℕ:=2
  have hPower : 0<power:=by decide
  let N:=initial.indices 15010
  let M:=initial.indices 15011
  let sourceF:=initial.indices 15012
  let sourceG:=initial.indices 15013
  let arena:=initial.indices 15014
  have hN : initial.indices 15010=N:=rfl
  have hM : initial.indices 15011=M:=rfl
  have hF : initial.indices 15012=sourceF:=rfl
  have hG : initial.indices 15013=sourceG:=rfl
  have hA : initial.indices 15014=arena:=rfl
  have hZero:=h.zero
  have hf:=h.degree_f
  have hg:=h.degree_g
  have hNonzero:=h.nonzero
  have hOrder:=h.degree_order
  have hFBefore:=h.f_before
  have hGBefore:=h.g_before
  have hFWords:=h.f_words
  have hGWords:=h.g_words
  let ready:=run probeAssignments initial
  have vals : ready.indices 2000=initial.indices 15010 ∧ ready.indices 2001=initial.indices 15011 ∧
      ready.indices 2002=initial.indices 15012 ∧ ready.indices 2003=initial.indices 15013 ∧
      ready.indices 2004=initial.indices 15014 := probe_values initial hZero
  obtain ⟨tc,v,ec,hc,nV,mV,bnV,bmV,dV,rV,endV,matV,tV,dWords,rWords,tWords,tSupport,
    globalV,memV,ixV,regV,costV⟩:=
    NLAPolynomialFullGcdRawContinuationExecution.continuedProgram_correct power N M sourceF sourceG arena
      hPower f g hf hg hNonzero hOrder hD {ready with pc:=0} rfl
      (vals.1.trans hN) (vals.2.1.trans hM) (vals.2.2.1.trans hF) (vals.2.2.2.1.trans hG)
      (vals.2.2.2.2.trans hA) hFBefore hGBefore
      (by simpa only [show ready.memory=initial.memory from run_memory _ _] using hFWords)
      (by simpa only [show ready.memory=initial.memory from run_memory _ _] using hGWords)
  have vZero : v.indices 15040=0 := (ixV _ (by decide)).trans
    ((probe_index_frame initial _ (by decide)).trans hZero)
  let out:=run nonbaseCacheAssignments {v with pc:=0}
  have output : out.indices 15010=v.indices 0 ∧ out.indices 15011=v.indices 1 ∧
      out.indices 15012=v.indices 15 ∧ out.indices 15013=v.indices 16 ∧
      out.indices 15024=v.indices 18 ∧ out.indices 15025=v.indices 19 ∧
      out.indices 15014=v.indices 17 := nonbase_cache_values {v with pc:=0} vZero
  obtain ⟨eo,ho,_⟩:=program_correct nonbaseCacheAssignments {v with pc:=0} rfl
  have middle:=sequence_execute (NLAPolynomialFullGcdRawContinuationProgram.continuedProgram power)
    (program nonbaseCacheAssignments) tc nonbaseCacheAssignments.length {ready with pc:=0} v out ec hc eo ho
  obtain ⟨er,hr,_⟩:=program_correct probeAssignments initial hpc
  have all:=sequence_execute (program probeAssignments)
    (sequence (NLAPolynomialFullGcdRawContinuationProgram.continuedProgram power) (program nonbaseCacheAssignments))
    probeAssignments.length (tc+1+nonbaseCacheAssignments.length) initial ready _ er hr middle.1 middle.2
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ all.1 hRun all.2 hHalt).2
  rw [←same]
  change out.indices 15014=continuationEnd N M arena f g
  rw [output.2.2.2.2.2.2,endV]
  norm_num only [continuationEnd,halfEnd,allocatedBound,power]
  ring

theorem base_frontier (size cut : ℕ)
    (originalF originalG f g : Polynomial ℂ) (initial final : MachineState) (ticks : ℕ)
    (hpc : initial.pc=0) (h : LoopInvariant originalF originalG size cut f g initial)
    (probe : ProbeOutput f g initial) (hStop : (halfPair f g).2=0)
    (hRun : execute (NLAPolynomialFullGcdOuterBase.baseProgram 4) ticks initial=some final)
    (hHalt : Halted (NLAPolynomialFullGcdOuterBase.baseProgram 4) final) :
    final.indices 15014=initial.indices 15014+4400*size := by
  obtain ⟨tb,v,eb,hb,baseO,countO,frontO,cCount,cWords,beforeC,nonzeroC,tWords,tSupport,
      weight,flag,zero,mem,ix,reg,cost⟩:=
    NLAPolynomialFullGcdOuterBase.baseProgram_correct 4 size cut (by decide)
      originalF originalG f g initial hpc h probe hStop
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ eb hRun hb hHalt).2
  rw [←same,frontO,h.capacity]
  ring

theorem positive_frontier (size cut : ℕ)
    (originalF originalG f g : Polynomial ℂ) (initial final : MachineState) (ticks : ℕ)
    (hpc : initial.pc=0) (h : LoopInvariant originalF originalG size cut f g initial)
    (hD : (halfPair f g).2≠0)
    (hRun : execute (NLAPolynomialFullGcdOuterPositive.positiveProgram 2) ticks initial=some final)
    (hHalt : Halted (NLAPolynomialFullGcdOuterPositive.positiveProgram 2) final) :
    final.indices 15014=continuationEnd (initial.indices 15010) (initial.indices 15011)
      (initial.indices 15014) f g+4400*size := by
  let power : ℕ:=2
  have hPower : 0<power:=by decide
  obtain ⟨tc,middle,ec,hc,nC,mC,bnC,bmC,growsC,fBeforeC,gBeforeC,tBeforeC,tCountC,
    fWordsC,gWordsC,tWordsC,tSupportC,weightC,memC,ixC,regC,costC⟩:=
    continueProgram_correct power (initial.indices 15010) (initial.indices 15011)
      (initial.indices 15012) (initial.indices 15013) (initial.indices 15014) hPower f g
      h.degree_f h.degree_g h.nonzero h.degree_order hD initial hpc h.zero rfl rfl rfl rfl rfl
      h.f_before h.g_before h.f_words h.g_words
  have kept (i : ℕ) (hi : i ∈ ([15000,15001,15004,15005,15022,15040] : List ℕ)) :
      middle.indices i=initial.indices i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ixC _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have capC:=kept 15000 (by simp)
  have sizeC:=kept 15001 (by simp)
  have rBaseC:=kept 15004 (by simp)
  have rCountC:=kept 15005 (by simp)
  have flagC:=kept 15022 (by simp)
  have zeroC:=kept 15040 (by simp)
  have rBeforeC : middle.indices 15004+8*middle.indices 15005 ≤ middle.indices 15014 := by
    rw [rBaseC,rCountC]
    exact h.matrix_before.trans growsC
  have rWordsC : TransformWords middle.memory (middle.indices 15004) (middle.indices 15005)
      (partialTransform cut originalF originalG) := by
    rw [rBaseC,rCountC]
    exact transformWords_transfer_below initial.memory middle.memory (initial.indices 15004)
      (initial.indices 15005) (initial.indices 15014) _ h.matrix_before
      (fun x hx=>memC x (Or.inl hx)) h.matrix_words
  have rSupportC : ∀ r < 4,(NLAPolynomialMatrixJoin.entry (partialTransform cut originalF originalG) r).degree <
      (middle.indices 15005 : WithBot ℕ) := by simpa only [rCountC] using h.matrix_support
  have countS : middle.indices 15025 ≤ middle.indices 15000 := by
    rw [tCountC,capC,h.capacity]
    have a:=h.count_f;have b:=h.count_g;omega
  have hk : 2 ≤ 2^power := by decide
  obtain ⟨tm,out,em,hm,baseO,countO,frontO,wordsO,memO,ixO,regO,costO⟩:=
    mergeProgram_correct (2^power) hk (continuedTransform f g) (partialTransform cut originalF originalG)
      {middle with pc:=0} rfl (zeroC.trans h.zero)
      (by rw [capC,h.capacity];have :=size_positive h;omega) countS
      (by rw [rCountC,capC,h.capacity];exact h.matrix_count)
      tSupportC rSupportC (le_of_eq tBeforeC) rBeforeC tWordsC rWordsC
  have middleFront:=continuation_frontier size cut originalF originalG f g initial middle tc hpc h hD ec hc
  have all:=sequence_execute (continueProgram power) (mergeProgram (2^power)) tc tm initial middle out ec hc em hm
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ all.1 hRun all.2 hHalt).2
  rw [←same]
  change out.indices 15014=continuationEnd (initial.indices 15010) (initial.indices 15011) (initial.indices 15014) f g+4400*size
  rw [frontO,capC,h.capacity,middleFront]
  norm_num only [power]
  ring

end NLAPolynomialFullGcdFrontierStages
end
