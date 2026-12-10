module

public import SpectralRegularisation.Implementation.RootBatchReferencePrepareCanonicalCenterWork
public import SpectralRegularisation.Implementation.RootBatchReferenceReadListedOrdinalWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCanonicalPairGuardWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def scheduleFineCell:=sequenceProgram (readListedOrdinal 190480 190575) (sequenceProgram prepareCanonicalCenter canonicalPairGuard)

theorem schedule_fine_cell {n h T B:ℕ} (x:Fin n→ℂ) (rows:List (Fin n)) (prior:GridKey)
    (a:MachineState) (pc:a.pc=0) (rdy:WindowReady x h B prior a) (dep:a.indices 190302=T) (hT:h≤T)
    (rad:∀ i,‖x i‖≤2) (words:StoredOrdinals rows (a.indices 190480) a.memory) (fit:a.indices 190575<rows.length)
    (paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    let i:=rows[a.indices 190575]
    let I:=sourceKey (cellWidth h) (x i)
    ∃ t f,execute scheduleFineCell t a=some f ∧ Halted scheduleFineCell f ∧ t≤38*Nat.clog 2 (n+1)+117 ∧
      LocatedRange x h I (f.indices 190436) (f.indices 190360) ∧ f.indices 190436<f.indices 190360 ∧
      (f.indices 190571=1 ↔ ((spatialPermutation x h).symm i).val=f.indices 190436) ∧
      (f.indices 190571=0 ∨ f.indices 190571=1) ∧ f.memory=a.memory ∧
      (∀ q,190572<q → f.indices q=a.indices q) ∧ ∀ q,190572<q → f.registers q=a.registers q:=by
  intro i I
  obtain ⟨t,b,first,hb,tc,id,bm,bi,br⟩:=read_listed_ordinal rows 190480 190575 a pc words fit
  let e:={b with pc:=0}
  have r:WindowReady x h B prior e:=by
    refine ⟨(bi _ (by decide) (by decide)).trans rdy.dimension,(bi _ (by decide) (by decide)).trans rdy.level,
      (bi _ (by decide) (by decide)).trans rdy.stride,(bi _ (by decide) (by decide)).trans rdy.startAddr,
      (bi _ (by decide) (by decide)).trans rdy.depth,(bi _ (by decide) (by decide)).trans rdy.leaves,
      (br _ (by decide)).trans rdy.radix,(br _ (by decide)).trans rdy.cx,(br _ (by decide)).trans rdy.cy,?_,?_⟩
    · change _≤b.indices 31;rw [bi _ (by decide) (by decide)];exact rdy.room
    · change StoredSpatialLevel x h _ b.memory;rw [bm];exact rdy.stored
  have path:PathWords x T (e.indices 190340) e.memory i:=by
    change PathWords x T (b.indices 190340) b.memory i;rw [bi _ (by decide) (by decide),bm];exact paths i
  obtain ⟨g,point,hg,window,save,gm,gi,gr⟩:=prepare_canonical_center x i prior e rfl r ((bi _ (by decide) (by decide)).trans dep) hT id path
  obtain ⟨v,f,guard,hf,vc,range,occ,exactFlag,flagBin,fm,fi,fr⟩:=canonical_pair_guard x i B {g with pc:=0} rfl rad save (window.at_pc 0)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hb (execute_sequence _ _ _ _ _ _ _ point hg guard),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,range,occ,exactFlag,flagBin,fm.trans (gm.trans bm),
    fun q gt=>(fi q (by omega)).trans ((gi q gt).trans (bi q (by omega) (by simp;omega))),
    fun q gt=>(fr q (by omega)).trans ((gr q gt).trans (br q (by omega)))⟩
  change t+1+(19+1+v)≤_;omega
end NLARootBatch.MomentGeometry
end
