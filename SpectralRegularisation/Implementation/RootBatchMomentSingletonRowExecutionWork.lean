module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonRowCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry
def singletonLabelMomentAddress (a : MachineState) (label : ℕ) := a.indices 192100+
  2*((a.indices 192104+label)*a.indices 192101+coarseMomentFeatureId a)
/-- One row of the actual neighborhood list is decoded, scaled from the
corresponding cached product coordinate, stored, and the row counter advanced. -/
theorem singleton_moment_row_step {k : ℕ} (xs : List (Fin k)) (a : MachineState) (pc : a.pc=0)
    (words : StoredOrdinals xs (a.indices 190480) a.memory) (fit : a.indices 192500<xs.length) :
    ∃ t f,execute singletonMomentRowStep t a=some f ∧ Halted singletonMomentRowStep f ∧
      t≤56+11*Nat.clog 2 (k+1) ∧ f.indices 192500=a.indices 192500+1 ∧
      NLAPolynomialDegree.readComplex f.memory (singletonLabelMomentAddress a xs[a.indices 192500].val) 0=
        (a.registers 192520:ℂ)*NLAPolynomialDegree.readComplex a.memory (singletonMomentSource a) 0 ∧
      (∀ x,x≠singletonLabelMomentAddress a xs[a.indices 192500].val →
        x≠singletonLabelMomentAddress a xs[a.indices 192500].val+1 → f.memory x=a.memory x) ∧
      (∀ j,singletonRowIndexPrivate (some j)=false → f.indices j=a.indices j) ∧
      (∀ j,singletonRowRealPrivate (some j)=false → f.registers j=a.registers j) := by
  obtain ⟨u,b,read,hb,cost,label,bm,bi,br⟩:=read_listed_ordinal xs 190480 192500 a pc words fit
  let c:={b with pc:=0}
  obtain ⟨publish,hp,_⟩:=program_correct publishSingletonLabel c rfl
  let e:={run publishSingletonLabel c with pc:=0}
  have em:e.memory=a.memory:=(run_memory _ _).trans bm
  have er:e.registers 192520=a.registers 192520:=
    (congrFun (run_reals publishSingletonLabel c) _).trans (br _ (by decide))
  have ei (j : ℕ) (lo : 5≤j) (outside : j∉[185240,185241,185242,192501,192518]) :
      e.indices j=a.indices j := by
    have ok:=outside;simp at ok
    have old:e.indices j=b.indices j := by
      simp [e,c,publishSingletonLabel,run,applyAssignment,destination,value,Function.update_apply,ok]
    exact old.trans (bi j lo (by simp;tauto))
  have newLabel:e.indices 192501=xs[a.indices 192500].val := by
    simpa [e,c,publishSingletonLabel,run,applyAssignment,destination,value] using label
  have coarse:coarseMomentFeatureId e=coarseMomentFeatureId a := by
    simp only [coarseMomentFeatureId,ei 192400 (by decide) (by decide),ei 192407 (by decide) (by decide),
      ei 192401 (by decide) (by decide),ei 192408 (by decide) (by decide),ei 192405 (by decide) (by decide)]
  have source:singletonMomentSource e=singletonMomentSource a := by
    simp only [singletonMomentSource,coarseMomentProductBase,coarse,
      ei 192200 (by decide) (by decide),ei 192201 (by decide) (by decide),ei 192408 (by decide) (by decide),
      ei 192402 (by decide) (by decide),ei 192403 (by decide) (by decide),ei 192500 (by decide) (by decide)]
  have address:singletonMomentAddress e=singletonLabelMomentAddress a xs[a.indices 192500].val := by
    simp only [singletonMomentAddress,singletonLabelMomentAddress,coarse,newLabel,
      ei 192100 (by decide) (by decide),ei 192104 (by decide) (by decide),ei 192101 (by decide) (by decide)]
  obtain ⟨z,write,hz,data,mem,zi,zr⟩:=write_cached_singleton_moment e rfl
  let z0:={z with pc:=0}
  obtain ⟨advance,ha,_⟩:=program_correct advanceSingletonRow z0 rfl
  let f:=relocateState (readListedOrdinal 190480 192500).length
    (relocateState (program publishSingletonLabel).length
      (relocateState writeCachedSingletonMoment.length (run advanceSingletonRow z0)))
  have fm:f.memory=z.memory:=run_memory _ _
  have counter:z.indices 192500=a.indices 192500:=
    (zi _ (by decide)).trans (ei _ (by decide) (by decide))
  have ex:execute singletonMomentRowStep (u+1+(2+1+(33+1+2))) a=some f :=
    execute_sequence _ _ _ _ _ _ _ read hb
      (execute_sequence _ _ _ _ _ _ _ publish hp (execute_sequence _ _ _ _ _ _ _ write hz advance))
  obtain ⟨ix,re⟩:=singleton_row_frames ex
  refine ⟨_,f,ex,halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ ha)),
    by omega,?_,?_,?_,ix,re⟩
  · change (run advanceSingletonRow z0).indices 192500=a.indices 192500+1
    simp [advanceSingletonRow,run,applyAssignment,destination,value,z0,counter]
  · rw [fm]
    simpa only [address,source,em,er] using data
  · intro x h0 h1
    exact (congrFun fm x).trans ((mem x (by simpa only [address] using h0)
      (by simpa only [address] using h1)).trans (congrFun em x))
#print axioms singleton_moment_row_step
end NLARootBatch.MomentConstruction
end
