module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateStoreWork

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace NLARootAssemblyCoordinateUpdate
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath NLARootSeedPhysicalGramNormalize
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt NLABalancedRecoveryStageSequence
  NLARootAssemblyCoordinateDecision NLARootAssemblyCoordinateStore
open scoped Classical

def guard : Program := [.indexBranchLT 147610 92091 1 2,.halt]
def guardedStore : Program := embedProgram guard storeProgram [] .halt
def updateProgram : Program := sequenceProgram coordinateProgram guardedStore

theorem skip_guard (s : MachineState) (z : s.indices 147610=0) (one : s.indices 92091=1) :
    execute guardedStore 1 {s with pc:=0}=some {s with pc:=1} ∧
    Halted guardedStore {s with pc:=1} := by
  simp [execute,step,Halted,guardedStore,embedProgram,guard,z,one]

theorem enter_guard (s : MachineState) (z : s.indices 147610=1) (one : s.indices 92091=1) :
    execute guardedStore 1 {s with pc:=0}=some (relocateState guard.length {s with pc:=0}) := by
  simp [execute,step,guardedStore,embedProgram,guard,relocateState,z,one]

structure Result (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial final : MachineState) : Prop
    extends Parameters n source output reference residual frontier final where
  counter : final.indices 92010=j.val
  flag : final.indices 147610=(if f j∈Submodule.span ℂ (f '' Set.Iio j) then 0 else 1)
  previous : ∀ i : Fin n,i.val<j.val →
    outputColumn n output final.memory i=scaledGram f c i
  accepted : f j∉Submodule.span ℂ (f '' Set.Iio j) →
    0<computedScale final ∧
    outputColumn n output final.memory j=scaledGram f (updatedScale c j (computedScale final)) j ∧
    (127/128:ℝ)≤‖outputColumn n output final.memory j‖^2 ∧ ‖outputColumn n output final.memory j‖^2≤1
  skipped : f j∈Submodule.span ℂ (f '' Set.Iio j) →
    ∀ a,a<reference ∨ frontier≤a → final.memory a=initial.memory a
  memory : ∀ a,a<output+2*n*j.val ∨ frontier≤a → final.memory a=initial.memory a
  indices : ∀ i : ℕ, 150000 ≤ i → final.indices i=initial.indices i
  reals : ∀ i : ℕ, 200 ≤ i → final.registers i=initial.registers i

/-- One complete trial uses the score of the computed residual to control a genuine RAM branch.
On acceptance it writes the normalized column, and on rejection it preserves the whole output. -/
theorem update_current (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (hc : ∀ i,c i ≠ 0) (s : MachineState) (pc : s.pc=0)
    (params : Parameters n source output reference residual frontier s)
    (counter : s.indices 92010=j.val)
    (sourceWord : ∀ i : Fin n, matrixColumn n source s.memory i=f i)
    (prev : ∀ i : Fin n, i.val<j.val → outputColumn n output s.memory i=scaledGram f c i) :
    ∃ t final,execute updateProgram t s=some final ∧ Halted updateProgram final ∧
      t≤(44*n+28)*j.val+141*n+265 ∧ Result n source output reference residual frontier f c j s final := by
  classical
  obtain ⟨t,m,em,hm,clock,mem,square,pm,jm,rv,im,rm,flag⟩ :=
    coordinate_test_full _ _ _ _ _ _ f c j hc s pc params counter sourceWord prev
  have bound:=NLARootSeedPhysicalGramControl.output_row_before_reference n output j.val j.isLt
  rw [←params.reference_eq] at bound
  have bound' : reference≤frontier := by have := params.residual_eq;have := params.frontier_eq;omega
  have old (i : Fin n) (hi : i.val<j.val) : outputColumn n output m.memory i=scaledGram f c i :=
    (output_column_prefix_eq n output reference m.memory s.memory (by rw [params.reference_eq])
      (fun a ha=>mem a (Or.inl ha)) i).trans (prev i hi)
  by_cases inside : f j∈Submodule.span ℂ (f '' Set.Iio j)
  · have z : m.indices 147610=0 := by simpa [inside] using flag
    obtain ⟨eg,hg⟩:=skip_guard m z pm.one
    have ex:=execute_sequence coordinateProgram guardedStore s m {m with pc:=1} t 1 em hm eg
    refine ⟨_,_,ex,halted_sequence _ _ _ hg,by omega,?_⟩
    refine ⟨pm.pc_transfer _,jm,flag,old,fun no=>False.elim (no inside),fun _=>mem,?_,im,rm⟩
    intro a ha
    apply mem;omega
  · have z : m.indices 147610=1 := by simpa [inside] using flag
    obtain ⟨u,o,eo,ho,uc,rs⟩ := normalize_current _ _ _ _ _ _ f c j inside hc {m with pc:=0}
      rfl (pm.pc_transfer _) jm rv
    have run:=embedProgram_execute guard storeProgram [] .halt u {m with pc:=0} o eo
    have exg:=NLAScalarTrialSelector.execute_trans guardedStore 1 u _ _ _ (enter_guard m z pm.one) run
    have hg : Halted guardedStore (relocateState guard.length o) := embedProgram_halt_target guard storeProgram [] .halt o ho
    have ex:=execute_sequence coordinateProgram guardedStore s m _ t (1+u) em hm exg
    refine ⟨_,_,ex,halted_sequence _ _ _ hg,by omega,?_⟩
    refine ⟨rs.toParameters.pc_transfer _,rs.column,(rs.indices 147610 (by decide)).trans flag,?_,?_,
      fun yes=>False.elim (inside yes),?_,?_,?_⟩
    · intro i hi; exact (rs.previous_columns i hi).trans (old i hi)
    · exact fun _=>⟨rs.scale_positive,rs.normalized_column,rs.squared_window⟩
    · intro a ha
      exact (rs.memory a (by omega)).trans (mem a (by omega))
    · exact fun i hi=>(rs.indices i (by omega)).trans (im i hi)
    · exact fun i hi=>(rs.reals i hi).trans (rm i hi)

end NLARootAssemblyCoordinateUpdate
end
