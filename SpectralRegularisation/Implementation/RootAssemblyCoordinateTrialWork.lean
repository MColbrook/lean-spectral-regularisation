module


public import SpectralRegularisation.Implementation.RootSeedPhysicalGramTriangularWork

@[expose] public section

noncomputable section

namespace NLARootAssemblyCoordinateTrial

open DeterministicSpectralRegularisation Matrix NLARootSeedGramSchmidt InnerProductSpace
open NLARootSeedPhysicalGramMath NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramProgram
open NLARootSeedPhysicalGramParameters NLARootSeedPhysicalGramState
open NLAVectorProjectionEuclidean NLABalancedRecoveryStageSequence
open scoped BigOperators

/-- A trial candidate has zero completed projection residual exactly when
the retained predecessor columns already span it. No assumption is made
about any subsequent columns or about the new candidate itself. -/
theorem residual_zero_iff {n : ℕ} (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ)
    (hc : ∀ i,c i ≠ 0) (j : Fin n) :
    partialResidual (scaledGram f c) f j j.val = 0 ↔ f j ∈ Submodule.span ℂ (f '' Set.Iio j) := by
  let u := scaledGram f c
  let V := Submodule.span ℂ (u '' Set.Iio j)
  have hV : V=Submodule.span ℂ (f '' Set.Iio j) := scaledGram_span_Iio f c hc j
  have hsum : (∑ i ∈ Finset.Iio j,projectionTerm u f j i) ∈ V := by
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,Finset.mem_Iio.mp hi,rfl⟩
  change partialResidual u f j j.val = 0 ↔ _
  rw [partialResidual,prefix_at_index,←hV]
  constructor
  · intro h
    exact sub_eq_zero.mp h ▸ hsum
  · intro h
    let r := f j-∑ i ∈ Finset.Iio j, projectionTerm u f j i
    have hr : r ∈ V := Submodule.sub_mem _ h hsum
    have heq : r=gramSchmidt ℂ f j := by
      simpa only [partialResidual,prefix_at_index,u,r] using partialResidual_complete f c hc j
    have uj : u j=c j • r := by rw [heq]; rfl
    have orth := scaledGram_inner_prefix f c j r hr
    change inner ℂ (u j) r=0 at orth
    rw [uj,inner_smul_left] at orth
    have hr0 := (mul_eq_zero.mp orth).resolve_left (by simpa using hc j)
    exact inner_self_eq_zero.mp hr0

def testProgram : Program := sequenceProgram normalizationSetup NLAVectorSquaredSumProgram.squaredSumProgram

/-- The ordinary real RAM reads the squared residual through a fixed counted
sum and leaves all vector memory intact. Register 64 can be compared with zero. -/
theorem squared_test (n residual : ℕ) (s : MachineState)
    (hn : s.indices 92000=n) (hr : s.indices 92004=residual) (hz : s.indices 92090=0) :
    ∃ final,execute testProgram (13+10*n) {s with pc:=0}=some final ∧ Halted testProgram final ∧
      final.memory=s.memory ∧ final.registers 64=‖vector n 1 residual s.memory‖^2 := by
  let prepared:=normalizationSetupState {s with pc:=0}
  have start := normalizationSetup_execution {s with pc:=0} rfl
  have inputs : NLAVectorSquaredSumData.Inputs n residual 1 {prepared with pc:=0} := by
    constructor <;> simp [prepared,normalizationSetupState,hn,hr,hz]
  obtain ⟨t,he,hh,_,result⟩:=NLAVectorSquaredSumLoop.squaredSumProgram_correct n residual 1
    {prepared with pc:=0} rfl inputs
  have exe:=execute_sequence normalizationSetup NLAVectorSquaredSumProgram.squaredSumProgram
    {s with pc:=0} prepared t 5 (7+10*n) start.1 start.2 he
  refine ⟨relocateState normalizationSetup.length t,?_,halted_sequence _ _ _ hh,result.memory,?_⟩
  · rw [show 13+10*n=5+1+(7+10*n) by omega]
    exact exe
  · exact result.sum.trans (NLAVectorProjectionEuclidean.value_norm _ _ _ _)

/-- Both physical traces in one coordinate trial. The gather/projection segment
stops before dividing by a new vector length. Its successor test accepts
precisely when the new column is outside the span, including when the new
candidate repeats an earlier coordinate. -/
theorem candidate_trial (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (hc : ∀ i,c i ≠ 0) (s : MachineState) (pc : s.pc=address 2)
    (params : Parameters n source output reference residual frontier s)
    (counter : s.indices 92010=j.val)
    (sourceWord : ∀ i : Fin n, matrixColumn n source s.memory i=f i)
    (prev : ∀ i : Fin n, i.val<j.val → outputColumn n output s.memory i=scaledGram f c i) :
    ∃ t probed tested, execute gramProgram t s=some probed ∧ probed.pc=address 10 ∧
      t≤(44*n+28)*j.val+16*n+11 ∧
      execute testProgram (13+10*n) {probed with pc:=0}=some tested ∧ Halted testProgram tested ∧
      tested.memory=probed.memory ∧
      tested.registers 64=‖partialResidual (scaledGram f c) f j j.val‖^2 ∧
      (tested.registers 64=0 ↔ f j∈Submodule.span ℂ (f '' Set.Iio j)) ∧
      (0<tested.registers 64 ↔ f j∉Submodule.span ℂ (f '' Set.Iio j)) := by
  obtain ⟨gathered,eg,pg,hg⟩ := NLARootSeedPhysicalGramGatherLoop.column_gather_correct
    n source output reference residual frontier j.val s pc params counter j.isLt
  have jg : gathered.indices 92010=j.val := (hg.indices _ (Or.inl (by decide))).trans counter
  have hgref:=(gathered_reference_vector _ _ _ _ _ _ j s gathered hg).trans (sourceWord j)
  have hgres:=(gathered_residual_vector _ _ _ _ _ _ j s gathered hg).trans (sourceWord j)
  have hgprev (i : Fin n) (hi : i.val<j.val) :
      outputColumn n output gathered.memory i=scaledGram f c i := by
    have h := output_column_prefix_eq n output reference gathered.memory s.memory
      (by rw [params.reference_eq]) (fun a ha=>hg.memory a (Or.inl ha)) i
    exact h.trans (prev i hi)
  obtain ⟨ti,probed,ei,pi,cost,hp⟩ := NLARootSeedPhysicalGramInnerLoop.initialized_inner_loop
    _ _ _ _ _ _ f c j gathered pg hg.toParameters jg hgref hgres hgprev
  obtain ⟨tested,et,ht,mem,value⟩ := squared_test n residual probed hp.count hp.residualWord hp.zero
  have ex := NLAScalarTrialSelector.execute_trans gramProgram (16*n+7) ti s gathered probed eg ei
  rw [hp.residual_vector] at value
  have hz : tested.registers 64=0 ↔ f j∈Submodule.span ℂ (f '' Set.Iio j) := by
    rw [value,←residual_zero_iff f c hc j]
    simp
  have hnon : 0≤tested.registers 64 := value.symm ▸ sq_nonneg _
  refine ⟨16*n+7+ti,probed,tested,ex,pi,by omega,et,ht,mem,value,hz,?_⟩
  rw [←hz]
  constructor
  · exact fun h=>ne_of_gt h
  · exact fun h=>lt_of_le_of_ne hnon (Ne.symm h)

end NLARootAssemblyCoordinateTrial
end
