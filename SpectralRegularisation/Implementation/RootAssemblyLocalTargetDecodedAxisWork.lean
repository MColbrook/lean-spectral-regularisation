module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPhysicalLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLANaturalIndexCode
def decodedTaylorAxis(column:Bool):=sequenceProgram recoverGroupLevel (readTaylorAxis column)
def decodedAxisKept(column:Bool)(j:ℕ):Prop:=5≤j ∧
  j∉[193172,193223,193224,193226,185240,185241,185242,191402,191403,191404,191405,191406,191408,191409] ∧
  j∉(taylorAxisArgs column).map destination
instance(column:Bool)(j:ℕ):Decidable (decodedAxisKept column j):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem decoded_taylor_axis {k T h:ℕ}(column:Bool)(x:Fin k→ℂ)(z:ℂ)(I:GridKey)
    (a:MachineState)(pc:a.pc=0)(level:a.indices 191401/1681=h)(size:a.indices 193173=k)
    (stored:StoredCandidate x z T h I (a.indices 191400+4*a.indices 191401) a.memory):
    ∃ t f l u bit,execute (decodedTaylorAxis column) t a=some f ∧ Halted (decodedTaylorAxis column) f ∧
      t≤3*h+46+11*Nat.clog 2 (k+1) ∧ LocatedRange x h I l u ∧ (bit=1 ↔ I∈acceptedKeys x z T h) ∧
      (bit=0 ∨ bit=1) ∧ (bit=1 → l<k) ∧
      axisAt column f=taylorAxis h k (a.indices 193174) (a.indices 193175) (a.indices 191401) l bit ∧
      f.memory=a.memory ∧ (∀ j,decodedAxisKept column j → f.indices j=a.indices j) ∧
      ∀ j,4≤j → j∉[191407,190440,190441,191408] → f.registers j=a.registers j:=by
  obtain ⟨b,op,hb,computedLevel,_,bm,br,bi⟩:=recover_group_level a pc
  let c:MachineState:={b with pc:=0}
  have ptr:c.indices 191400=a.indices 191400:=bi _ (by decide)
  have o:c.indices 191401=a.indices 191401:=bi _ (by decide)
  have recd:StoredCandidate x z T h I (c.indices 191400+4*c.indices 191401) c.memory:=by
    rw [ptr,o,show c.memory=a.memory from bm];exact stored
  obtain ⟨v,f,l,u,bit,run,hf,cost,r,valid,binary,small,axis,mem,idx,reg⟩:=
    read_taylor_axis column x z I c rfl (computedLevel.trans level) ((bi _ (by decide)).trans size) recd
  rw [show c.indices 193174=a.indices 193174 from bi _ (by decide),show c.indices 193175=a.indices 193175 from bi _ (by decide),o] at axis
  refine ⟨_,_,l,u,bit,execute_sequence _ _ _ _ _ _ _ op hb run,halted_sequence _ _ _ hf,
    by rw [level];omega,r,valid,binary,small,axis,mem.trans bm,?_,fun j lo ok=>(reg j lo ok).trans (congrFun br j)⟩
  intro j ok;obtain ⟨lo,first,next⟩:=ok;simp at first
  exact (idx j lo (by simp;tauto) next).trans (bi j (by simp;tauto))
end NLARootBatch.LocalTarget
end
