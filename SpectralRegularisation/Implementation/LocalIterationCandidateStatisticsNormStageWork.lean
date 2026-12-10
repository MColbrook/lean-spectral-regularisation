module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsCacheWork

@[expose] public section

/-! Actual argument setup, exact squared-sum kernel and paired-word store.
The metadata premises are discharged by the caller's literal setters;
neither a norm value nor any successful future execution is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsNormStage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAPolynomialDegree NLALocalIterationCandidateStatisticsData

def sources (args : List Assignment) : List Program := [program args,
  NLAVectorSquaredSumProgram.squaredSumProgram,
  NLALocalIterationCandidateStatisticsScalar.storeProgram]

def ticks (args : List Assignment) (n : ℕ) : ℕ := args.length+1+(7+10*n+1+(4+1+0))

structure Result (args : List Assignment) (n source target : ℕ) (initial final : MachineState) : Prop where
  word : readComplex final.memory target 0=(NLAVectorSquaredSumProgram.value n 1 source initial.memory:ℂ)
  memory : ∀ a : ℕ,a≠target → a≠target+1 → final.memory a=initial.memory a
  protected_indices : ∀ i,Protected i → final.indices i=initial.indices i
  indices : ∀ i,47200 ≤ i → (i<59000 ∨ 59106 ≤ i) → (i<113600 ∨ 113700 ≤ i) →
    final.indices i=initial.indices i
  registers : ∀ i,67 ≤ i → final.registers i=initial.registers i
  setup_indices : ∀ i,59106 ≤ i → i≠113661 →
    final.indices i=(run args {initial with pc:=0}).indices i

/-- Attributed generic charged-chain list composition; zero repeated credit. -/
theorem chain_append {left right : List Program} {initial middle final : MachineState} {a b : ℕ}
    (hl : ChainExecution left initial a middle) (hr : ChainExecution right middle b final) :
    ChainExecution (left++right) initial (a+b) final := by
  induction hl generalizing final b with
  | nil s => simpa only [List.nil_append,Nat.zero_add] using hr
  | cons source rest input stage output first remaining execution halted tail ih =>
    simpa only [List.cons_append,Nat.add_assoc] using
      ChainExecution.cons source (rest++right) input stage final first (remaining+b)
        execution halted (ih hr)

theorem norm_store (args : List Assignment) (n source target : ℕ) (initial : MachineState)
    (hInput : NLAVectorSquaredSumData.Inputs n source 1 (run args {initial with pc:=0}))
    (hTarget : (run args {initial with pc:=0}).indices 113660=target)
    (hOne : (run args {initial with pc:=0}).indices 113691=1)
    (hProtected : ∀ i,Protected i → (run args {initial with pc:=0}).indices i=initial.indices i)
    (hIndices : ∀ i,47200 ≤ i → (i<59000 ∨ 59106 ≤ i) → (i<113600 ∨ 113700 ≤ i) →
      (run args {initial with pc:=0}).indices i=initial.indices i) :
    ∃ final,ChainExecution (sources args) initial (ticks args n) final ∧ Result args n source target initial final := by
  let ready:=run args {initial with pc:=0}
  obtain ⟨heReady,hhReady,_⟩:=program_correct args {initial with pc:=0} rfl
  obtain ⟨summed,heSum,hhSum,_,hs⟩:=NLAVectorSquaredSumLoop.squaredSumProgram_correct n source 1
    {ready with pc:=0} rfl (by exact {hInput with})
  have hTargetS : summed.indices 113660=target:=
    (hs.indices 113660 (Or.inr (by decide))).trans hTarget
  have hOneS : summed.indices 113691=1:=
    (hs.indices 113691 (Or.inr (by decide))).trans hOne
  obtain ⟨final,heStore,hhStore,_,hWord,hm,hi,hr⟩:=
    NLALocalIterationCandidateStatisticsScalar.store_correct {summed with pc:=0} rfl hOneS
  have hMemoryReady : ready.memory=initial.memory:=run_memory args {initial with pc:=0}
  have hMemorySum : summed.memory=initial.memory:=hs.memory.trans hMemoryReady
  have hValue : summed.registers 64=NLAVectorSquaredSumProgram.value n 1 source initial.memory := by
    have h:=hs.sum
    change summed.registers 64=NLAVectorSquaredSumProgram.value n 1 source ready.memory at h
    rwa [hMemoryReady] at h
  have hTrace : ChainExecution (sources args) initial (ticks args n) final :=
    .cons _ _ initial ready final args.length _ heReady hhReady
      (.cons _ _ ready summed final (7+10*n) _ heSum hhSum
        (.cons _ [] summed final final 4 0 heStore hhStore (.nil final)))
  refine ⟨final,hTrace,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hTargetS,hValue] using hWord
  · intro a h0 h1
    exact (hm a (by simpa only [hTargetS] using h0) (by simpa only [hTargetS] using h1)).trans
      (congrFun hMemorySum a)
  · intro i hCore
    have hNot : i≠113661 := by unfold Protected at hCore;omega
    have hOutside : i<59100 ∨ 59106 ≤ i := by unfold Protected at hCore;omega
    exact (hi i hNot).trans ((hs.indices i hOutside).trans (hProtected i hCore))
  · intro i hLow hSum hPrivate
    have hNot : i≠113661 := by omega
    have hOutside : i<59100 ∨ 59106 ≤ i := by omega
    exact (hi i hNot).trans ((hs.indices i hOutside).trans (hIndices i hLow hSum hPrivate))
  · intro i hLow
    exact (hr i (by omega)).trans ((hs.reals i (Or.inr hLow)).trans
      (congrFun (run_reals args {initial with pc:=0}) i))
  · intro i hLow hNot
    exact (hi i hNot).trans (hs.indices i (Or.inr hLow))

end NLALocalIterationCandidateStatisticsNormStage
end
