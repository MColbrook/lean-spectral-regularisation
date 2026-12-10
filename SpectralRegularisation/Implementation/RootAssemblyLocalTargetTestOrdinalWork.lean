module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetFinestWindowWork
public import SpectralRegularisation.Implementation.RootBatchReferenceInspectNonemptyLeafWork
public import SpectralRegularisation.Implementation.RootBatchMomentNaturalReadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def testLowOrdinal:=sequenceProgram momentReadNatural (sequenceProgram (testRepresentative false) (program saveUnresolvedLeaf))
def ordinalIKept(q:ℕ):Prop:=5≤q ∧ q∉[185241,185242,190310,190513,190514,190515,190516,190517,190565,190566,190567,190568]
def ordinalRKept(q:ℕ):Prop:=4≤q ∧ (q<190310 ∨ 190319<q) ∧ q∉[190412,190413,190414,190442,190440,190441]
instance(q:ℕ):Decidable (ordinalIKept q):=inferInstanceAs (Decidable (_ ∧ _))
instance(q:ℕ):Decidable (ordinalRKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem test_low_ordinal {k T:ℕ}(x:Fin k→ℂ)(z:ℂ)(i:Fin k)(a:MachineState)(pc:a.pc=0)
    (word:a.memory (a.indices 185240)=(i.val:ℝ))(level:a.indices 190345=T)(depth:a.indices 190302=T)
    (path:PathWords x T (a.indices 190340) a.memory i)(rad:a.registers 190368=(2:ℝ)^T)(point:pointAt a=z):
    ∃ t f,execute testLowOrdinal t a=some f ∧ Halted testLowOrdinal f ∧ t≤61+11*Nat.clog 2 (k+1) ∧
      (f.indices 190565=1 ↔ firstFar z (x i) T=none) ∧ (f.indices 190565=0 ∨ f.indices 190565=1) ∧
      f.indices 190566=i.val ∧ f.memory=a.memory ∧ (∀ q,ordinalIKept q → f.indices q=a.indices q) ∧
      ∀ q,ordinalRKept q → f.registers q=a.registers q:=by
  classical
  obtain ⟨t,b,ex,hb,cost,ord,bm,bi,br⟩:=moment_read_natural a pc i.val word
  let c:MachineState:={b with pc:=0}
  have cb:c.indices 190340=a.indices 190340:=bi _ (by decide) (by decide) (by decide)
  have pp:PathWords x T (c.indices 190340) c.memory i:=by rw [cb,show c.memory=a.memory from bm];exact path
  have pz:pointAt c=z:=by rw [←point];exact Complex.ext (br 190410 (by decide)) (br 190411 (by decide))
  obtain ⟨d,step,hd,flag,dm,di,dr⟩:=test_representative x false i z c rfl
    ((bi _ (by decide) (by decide) (by decide)).trans depth) ((bi _ (by decide) (by decide) (by decide)).trans level)
    ord le_rfl pp ((br _ (by decide)).trans rad) pz
  let e:MachineState:={d with pc:=0}
  have pub:=program_correct saveUnresolvedLeaf e rfl
  let f:=run saveUnresolvedLeaf e
  have saved:f.indices 190565=1-d.indices 190310 ∧ f.indices 190566=e.indices 185241:=by
    simp [f,e,saveUnresolvedLeaf,run,applyAssignment,destination,value]
  have select:(f.indices 190565=1 ↔ firstFar z (x i) T=none) ∧ (f.indices 190565=0 ∨ f.indices 190565=1):=by
    rw [saved.1,no_far_at_finest]
    change d.indices 190310=(if far z (x i) T then 1 else 0) at flag
    rw [flag];by_cases yes:far z (x i) T <;> simp [yes]
  have cg:=Nat.clog_mono_right 2 (show i.val+1≤k+1 by omega)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb (execute_sequence _ _ _ _ _ _ _ step hd pub.1),
    halted_sequence _ _ _ (halted_sequence _ _ _ pub.2.1),?_,select.1,select.2,
    saved.2.trans ((di _ (by decide) (by decide)).trans ord),(run_memory _ _).trans (dm.trans bm),?_,?_⟩
  · change t+1+(41+1+4)≤_;omega
  · intro q ok;obtain ⟨low,no⟩:=ok;simp at no
    apply Eq.trans _ ((di q (by tauto) (by omega)).trans (bi q low (by tauto) (by tauto)))
    apply run_index_outside saveUnresolvedLeaf e q;intro op member eq
    have miss:q∉saveUnresolvedLeaf.map destination:=by simp [saveUnresolvedLeaf,destination];tauto
    exact miss (List.mem_map.mpr ⟨op,member,eq.symm⟩)
  · intro q ok;exact (congrFun (run_reals saveUnresolvedLeaf e) q).trans ((dr q ok.2.1 ok.2.2).trans (br q ok.1))
end NLARootBatch.LocalTarget
end
