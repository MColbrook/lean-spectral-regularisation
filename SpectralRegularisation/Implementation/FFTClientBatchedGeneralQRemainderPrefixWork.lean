module

/- Attributed source port of BatchedGeneralQRemainderPrefixWork; original pinned source SHA256 dc0a9284d7811e91fe0391d25961f5fd9a23074f5c65b0db9fef28a1130d5d14. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderAllocationWork

@[expose] public section

/-! Actual raw-input cache, whole monic quotient execution, and fixed
computed allocation. The only quotient pointer used by the suffix is the
pointer returned by this executed quotient call. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderPrefix
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedGeneralQQuotientData NLAFFTClientBatchedGeneralQQuotientSetup
open NLAFFTClientBatchedGeneralQRemainderData NLAFFTClientBatchedGeneralQRemainderInitial
open NLAFFTClientBatchedGeneralQRemainderAllocation
variable {q R : ℕ}

def allocationProgram : Program := sequenceProgram (program bufferAssignments) (program arenaAssignments)

def prefixProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (program initialAssignments)
    (sequenceProgram (NLAFFTClientBatchedGeneralQQuotientExecution.quotientProgram K scheme) allocationProgram)

def quotientBase (L : Layout) : ℕ := NLAFFTClientBatchedGeneralQLiftExecution.resultBase (liftLayout L)

theorem buffers_transfer (L : Layout) (qbase : ℕ) (s t : MachineState)
    (h : CachedBuffers L qbase s) (hi : ∀ i,30000 ≤ i → t.indices i=s.indices i) :
    CachedBuffers L qbase t := by
  refine ⟨dims_transfer L s t h.toCachedDims hi,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hi _ (by decide)).trans h.qbase_eq
  · exact (hi _ (by decide)).trans h.qend_eq
  · exact (hi _ (by decide)).trans h.words_eq
  · exact (hi _ (by decide)).trans h.common_eq
  · exact (hi _ (by decide)).trans h.right_eq
  · exact (hi _ (by decide)).trans h.modulus_base_eq
  · exact (hi _ (by decide)).trans h.quotient_base_eq
  · exact (hi _ (by decide)).trans h.first_eq
  · exact (hi _ (by decide)).trans h.second_eq
  · exact (hi _ (by decide)).trans h.result_eq

theorem prefixProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (Q : Polynomial ℂ)
    (hQ : Q.Monic) (hDegree : Q.natDegree=L.n)
    (s : MachineState) (hp : s.pc=0) (hi : Inputs L s)
    (hQS : L.qsource+2*(L.n+1) ≤ L.base) (hUS : L.usource+2*(L.width*L.n) ≤ L.base)
    (hVS : L.vsource+2*(L.width*L.n) ≤ L.base) (hWS : L.wsource+2*(L.rhs*L.n) ≤ L.base)
    (hWords : ∀ i<L.n+1,NLAPolynomialDegree.readComplex s.memory L.qsource i=Q.coeff i) :
    ∃ ticks t,execute (prefixProgram K scheme) ticks s=some t ∧ Halted (prefixProgram K scheme) t ∧
      ticks ≤ NLAFFTClientBatchedGeneralQQuotientExecution.quotientClock K q R L+61 ∧
      Cached L (quotientBase L) t ∧
      (∀ col : Fin L.rhs,∀ k<quotientCount L,
        NLAPolynomialDegree.readComplex t.memory (quotientBase L) (col.val*quotientCount L+k)=
          (NLAFFTClientBatchedGeneralQQuotientExecution.resultPolynomial L Q s.memory col).coeff k) ∧
      (∀ z,z<L.base → t.memory z=s.memory z) ∧
      (∀ i,30200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run initialAssignments s
  obtain ⟨ea,ha,_⟩:=program_correct initialAssignments s hp
  have ca : CachedDims L a:=initial_values L s hi
  have ia0 : Inputs L a:=initial_inputs L s hi
  have ia : Inputs L {a with pc:=0}:=
    ⟨ia0.n_eq,ia0.width_eq,ia0.rhs_eq,ia0.q_eq,ia0.u_eq,ia0.v_eq,ia0.w_eq,ia0.base_eq⟩
  obtain ⟨tb,b,eb,hb,cb,b15,b16,words,mb,ib,rb⟩:=
    NLAFFTClientBatchedGeneralQQuotientExecution.quotientProgram_correct K scheme hK hq L Q hQ hDegree
      {a with pc:=0} rfl ia hQS hUS hVS hWS (by simpa only [a,run_memory] using hWords)
  have cd : CachedDims L b:=dims_transfer L a b ca (fun i hi=>ib i (by omega))
  have b15' : b.indices 15=quotientBase L:=b15
  have b16' : b.indices 16=quotientEnd L (quotientBase L) := by
    simpa only [b15',quotientEnd,quotientCount,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using b16
  let c:=run bufferAssignments {b with pc:=0}
  obtain ⟨ec,hc,_⟩:=program_correct bufferAssignments {b with pc:=0} rfl
  have cd0 : CachedDims L {b with pc:=0}:=dims_transfer L b _ cd (fun _ _=>rfl)
  have cc : CachedBuffers L (quotientBase L) c:=buffer_values L _ {b with pc:=0} cd0 b15' b16'
  let d:=run arenaAssignments {c with pc:=0}
  obtain ⟨ed,hd,_⟩:=program_correct arenaAssignments {c with pc:=0} rfl
  have cc0 : CachedBuffers L (quotientBase L) {c with pc:=0}:=
    buffers_transfer L _ c _ cc (fun _ _=>rfl)
  have cache : Cached L (quotientBase L) d:=arena_values L _ {c with pc:=0} cc0
  let alloc:=relocateState (program bufferAssignments).length d
  have eAlloc:=execute_sequence (program bufferAssignments) (program arenaAssignments)
    {b with pc:=0} c d 20 21 (by simpa only [buffer_length] using ec) hc
      (by simpa only [arena_length] using ed)
  have hAlloc : Halted allocationProgram alloc:=halted_sequence _ _ d hd
  let tail:=relocateState (NLAFFTClientBatchedGeneralQQuotientExecution.quotientProgram K scheme).length alloc
  have eTail:=execute_sequence (NLAFFTClientBatchedGeneralQQuotientExecution.quotientProgram K scheme)
    allocationProgram {a with pc:=0} b alloc tb (20+1+21) eb hb eAlloc
  have hTail : Halted (sequenceProgram (NLAFFTClientBatchedGeneralQQuotientExecution.quotientProgram K scheme)
      allocationProgram) tail:=halted_sequence _ _ alloc hAlloc
  let t:=relocateState (program initialAssignments).length tail
  have eAll:=execute_sequence (program initialAssignments)
    (sequenceProgram (NLAFFTClientBatchedGeneralQQuotientExecution.quotientProgram K scheme) allocationProgram)
      s a tail 17 (tb+1+(20+1+21)) (by simpa only [initial_length] using ea) ha eTail
  have ct : Cached L (quotientBase L) t:=
    ⟨buffers_transfer L _ d t cache.toCachedBuffers (fun _ _=>rfl),cache.arena_eq⟩
  refine ⟨17+1+(tb+1+(20+1+21)),t,eAll,halted_sequence _ _ tail hTail,by omega,ct,?_,?_,?_,?_⟩
  · simpa only [t,tail,alloc,relocateState,c,d,a,run_memory,quotientBase,quotientCount,b15] using words
  · intro z hz
    exact (mb z hz).trans (congrFun (run_memory initialAssignments s) z)
  · intro i hi
    exact (allocation_high arenaAssignments (Or.inr rfl) {c with pc:=0} i hi).trans
      ((allocation_high bufferAssignments (Or.inl rfl) {b with pc:=0} i hi).trans
        ((ib i (by omega)).trans (initial_high s i hi)))
  · intro i hi
    exact (congrFun (run_reals arenaAssignments {c with pc:=0}) i).trans
      ((congrFun (run_reals bufferAssignments {b with pc:=0}) i).trans
        ((rb i hi).trans (congrFun (run_reals initialAssignments s) i)))

end NLAFFTClientBatchedGeneralQRemainderPrefix
