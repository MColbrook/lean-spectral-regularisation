module

/- Attributed source port of PolynomialArrayEvaluationScalarWork; original pinned source SHA256 1a436814beea5fa6f59c3ed225570cb1855d3bcd504b5540c9e161a960cf932a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationDataWork

@[expose] public section

/-! The actual scalar multipoint call inside the fixed row controller.
The selected polynomial is ghost data tied to ordinary coefficient words. -/
noncomputable section
namespace NLAFFTClientPolynomialArrayEvaluationScalar
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialArrayEvaluationProgram NLAFFTClientPolynomialArrayEvaluationData

theorem cached_transfer (E N m cb ob nb B j : ℕ) (s t : MachineState)
    (hs : Cached E N m cb ob nb B j s)
    (hi : ∀ i, 7000 ≤ i → t.indices i=s.indices i) :
    Cached E N m cb ob nb B j t := by
  rcases hs with ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
  constructor <;> first | exact (hi _ (by omega)).trans (by assumption)

theorem evaluation_ready (E N m cb ob nb B j : ℕ) (s : MachineState)
    (hc : Cached E N m cb ob nb B j s) :
    let t := run evaluationAssignments s
    t.indices 0=N ∧ t.indices 1=m ∧ t.indices 15=cb+2*j*N ∧
      t.indices 16=nb ∧ t.indices 17=B ∧
      Cached E N m cb ob nb B j t := by
  have hi (i : ℕ) (h : 7000 ≤ i) :
      (run evaluationAssignments s).indices i=s.indices i := by
    apply run_index_outside
    simp only [evaluationAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega
  refine ⟨?_,?_,?_,?_,?_,cached_transfer E N m cb ob nb B j s _ hc hi⟩ <;>
    simp [evaluationAssignments,run,applyAssignment,destination,value,
      hc.zero,hc.coefficients,hc.samples,hc.coefficientCursor,hc.nodes,hc.arena]

theorem evaluation_execute (k E N m cb ob nb B j : ℕ) (hk : 32 ≤ k)
    (p : Polynomial ℂ) (hp : p.degree<(N : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address k 2)
    (hc : Cached E N m cb ob nb B j s)
    (hBeforeNodes : cb+2*j*N+2*N ≤ nb) (hBeforeArena : nb+2*m ≤ B)
    (hCoeffs : ∀ i < N,
      NLAPolynomialDegree.readComplex s.memory (cb+2*j*N) i=p.coeff i) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧ t.pc=address k 4 ∧
      ticks ≤ NLAFFTClientPolynomialMultipointExecution.multipointClock k N m+7*m+19 ∧
      Cached E N m cb ob nb B j t ∧ B ≤ t.indices 2636 ∧
      (∀ i < m, NLAPolynomialDegree.readComplex t.memory (t.indices 2636) i=p.eval (i:ℂ)) ∧
      (∀ z, (z<nb ∨ nb+2*m ≤ z) →
        (z<B ∨ NLAFFTClientIntegerNodeMultipoint.endAddress k N m B ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 7020 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u := run evaluationAssignments {s with pc:=0}
  let ready := callResult k 2 3 u
  obtain ⟨he,hh,hpSetup⟩ := program_correct evaluationAssignments {s with pc:=0} rfl
  have hSetup := execute_call k 2 3 (NLANaturalIndexCode.program evaluationAssignments)
    (by decide) rfl s u hpc evaluationAssignments.length he hh
  have hCache0 : Cached E N m cb ob nb B j {s with pc:=0} := by
    rcases hc with ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
    exact ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
  obtain ⟨hN,hm,hcb,hnb,hB,hCache⟩ :=
    evaluation_ready E N m cb ob nb B j {s with pc:=0} hCache0
  have hReadyMem : ready.memory=s.memory := run_memory evaluationAssignments {s with pc:=0}
  have hReadyReals : ready.registers=s.registers := run_reals evaluationAssignments {s with pc:=0}
  have hReadyHigh (i : ℕ) (hi : 7000 ≤ i) : ready.indices i=s.indices i := by
    change (run evaluationAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    simp only [evaluationAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega
  obtain ⟨te,final,heval,hhalt,ht,hCount,hLower,hValues,hKeep,hNodes,hMem,hIdx,hReals⟩ :=
    NLAFFTClientIntegerNodeMultipoint.program_correct k N m (cb+2*j*N) nb B hk p hp
      {ready with pc:=0} rfl hN hm hcb hnb hB hBeforeNodes hBeforeArena
      (by simpa only [hReadyMem] using hCoeffs)
  have hCall := execute_call k 3 4 (NLAFFTClientIntegerNodeMultipoint.program k)
    (by decide) rfl ready final rfl te heval hhalt
  have hExec : execute (arrayProgram k) (evaluationAssignments.length+1+(te+1)) s=
      some (callResult k 3 4 final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨evaluationAssignments.length+1+(te+1),callResult k 3 4 final,
    hExec,rfl,?_,?_,hLower,hValues,?_,?_,?_⟩
  · simp only [evaluationAssignments,List.length_cons,List.length_nil] at *
    omega
  · apply cached_transfer E N m cb ob nb B j s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i hi)
  · intro z hz hza
    exact (hMem z hz hza).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i (by omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun hReadyReals i)

end NLAFFTClientPolynomialArrayEvaluationScalar
