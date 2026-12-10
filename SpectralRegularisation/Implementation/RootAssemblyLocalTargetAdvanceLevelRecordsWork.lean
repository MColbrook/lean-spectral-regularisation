module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLevelRecordRadixWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetScanGeometryWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSweepRadixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def recordStepIKept(q:ℕ):Prop:=recordKept q ∧ (q < 193216 ∨ 193218 < q) ∧ q∉[190521,190529,190345]
def recordStepRKept(q:ℕ):Prop:=recordRealKept q ∧ q≠190495 ∧ q≠190496 ∧ q≠190368
instance(q:ℕ):Decidable (recordStepIKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance(q:ℕ):Decidable (recordStepRKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
def targetRecordStep:=sequenceProgram levelCandidateRecords advanceSpatialLevel
theorem a_target_record_step {k T start frozen h:ℕ}{x:Fin k→ℂ}{z:ℂ}(a:MachineState)(pc:a.pc=0)
    (ctx:TargetScanGeometry x z T start frozen a)(bound:h≤T)(level:a.indices 190345=h)
    (radix:a.registers 190368=(2:ℝ)^h)(rad:∀ i,‖x i‖≤2):
    ∃ t f,execute targetRecordStep t a=some f ∧ Halted targetRecordStep f ∧
      t≤1681*(27*Nat.clog 2 (k+1)+202)+14 ∧ f.indices 190345=h+1 ∧ f.registers 190368=(2:ℝ)^(h+1) ∧
      f.indices 31=a.indices 31+4*1681 ∧ TargetScanGeometry x z T start frozen f ∧
      (∀ j (hj:j<(listStencil 20).length),StoredCandidate x z T h (offsetCell 20 (sourceKey (cellWidth h) z) (listStencil 20)[j]) (a.indices 31+4*j) f.memory) ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+4*1681≤y → f.memory y=a.memory y) ∧
      (∀ q,recordStepIKept q → f.indices q=a.indices q) ∧ (∀ q,recordStepRKept q → f.registers q=a.registers q):=by
  have table:OrdinalBank k a:=⟨ctx.ordRoom.trans ctx.present,ctx.ordinals⟩
  obtain ⟨t,b,ex,hb,price,top,returned,rows,mem,ix,reg⟩:=acquire_level_records_radix x z start a pc (ctx.levelScene h bound level radix) rad table
    bound (ctx.pathRoom.trans ctx.present) ctx.paths
  obtain ⟨move,hf,_,lev,dbl,bm,bi,br⟩:=advance_spatial_level b
  let f:=relocateState levelCandidateRecords.length (spatialNextState b)
  have frame(y:ℕ)(hit:y<a.indices 31 ∨ a.indices 31+4*1681≤y):f.memory y=a.memory y:=(congrFun bm y).trans (mem y hit)
  have findex(q:ℕ)(keep:recordStepIKept q):f.indices q=a.indices q:=(bi q keep.2.2).trans (ix q keep.1 keep.2.1)
  have freal(q:ℕ)(keep:recordStepRKept q):f.registers q=a.registers q:=(br q keep.2.2.2).trans (reg q keep.1 keep.2.1 keep.2.2.1)
  have ft:f.indices 31=a.indices 31+4*1681:=(bi _ (by decide)).trans top
  have fresh:TargetScanGeometry x z T start frozen f:=by
    apply ctx.transport (by have room:=ctx.present;omega) (fun y lower=>frame y (Or.inl (lower.trans_le ctx.present)))
    · intro q used;apply findex
      simp only [geometryPorts,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with h|h|h|h|h|h|h|h|h <;> subst q <;> decide
    · exact Complex.ext (freal 190410 (by decide)) (freal 190411 (by decide))
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ ex hb move,halted_sequence _ _ _ hf,by omega,?_,?_,ft,fresh,?_,frame,findex,freal⟩
  · exact lev.trans (congrArg (·+1) ((ix _ (by decide) (by decide)).trans level))
  · change (spatialNextState b).registers 190368=_
    rw [dbl,returned,pow_succ];ring
  · intro j hj;change StoredCandidate _ _ _ _ _ _ (spatialNextState b).memory;rw [bm];exact rows j hj
end NLARootBatch.LocalTarget
end
