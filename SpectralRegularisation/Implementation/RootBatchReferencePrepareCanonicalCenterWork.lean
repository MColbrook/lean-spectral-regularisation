module

public import SpectralRegularisation.Implementation.RootBatchReferenceRepresentativePathWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRectangleListPortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceVisitWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def publishPairCenter:Program:=[
  .indexLiteral 190572 0 1,.indexAdd 190570 185241 190572 2,
  .literal 190572 0 3,.add 190495 190440 190572 4,.add 190496 190441 190572 5,.halt]
def pairCenterState (a:MachineState):MachineState:=
  let ix:=Function.update (Function.update a.indices 190572 0) 190570 (a.indices 185241)
  let re:=Function.update (Function.update (Function.update a.registers 190572 0) 190495 (a.registers 190440)) 190496 (a.registers 190441)
  {a with pc:=5,indices:=ix,registers:=re}

theorem publish_pair_center (a:MachineState) (pc:a.pc=0):
    ∃ f,execute publishPairCenter 5 a=some f ∧ Halted publishPairCenter f ∧
      f.indices 190570=a.indices 185241 ∧ f.registers 190495=a.registers 190440 ∧ f.registers 190496=a.registers 190441 ∧
      f.memory=a.memory ∧ (∀ j,j≠190572 → j≠190570 → f.indices j=a.indices j) ∧
      ∀ j,j∉[190572,190495,190496] → f.registers j=a.registers j:=by
  refine ⟨pairCenterState a,?_,rfl,?_,?_,?_,rfl,?_,?_⟩
  · simp [publishPairCenter,execute,step,pc,pairCenterState]
  · simp [pairCenterState]
  · simp [pairCenterState]
  · simp [pairCenterState]
  · intro j a b;simp [pairCenterState,Function.update_apply,a,b]
  · intro j ok;simp at ok;simp [pairCenterState,Function.update_apply,ok]

def prepareCanonicalCenter:=sequenceProgram (loadSourceTestKeys false) publishPairCenter

theorem prepare_canonical_center {n h start T:ℕ} (x:Fin n→ℂ) (i:Fin n) (prior:GridKey)
    (a:MachineState) (pc:a.pc=0) (rdy:WindowReady x h start prior a)
    (dep:a.indices 190302=T) (hT:h≤T) (ix:a.indices 185241=i.val) (path:PathWords x T (a.indices 190340) a.memory i):
    ∃ f,execute prepareCanonicalCenter 19 a=some f ∧ Halted prepareCanonicalCenter f ∧
      WindowReady x h start (sourceKey (cellWidth h) (x i)) f ∧ f.indices 190570=i.val ∧ f.memory=a.memory ∧
      (∀ k,190572<k → f.indices k=a.indices k) ∧ ∀ k,190572<k → f.registers k=a.registers k:=by
  obtain ⟨b,load,hb,xw,yw,bm,bi,br⟩:=load_source_test_keys x false i a pc dep rdy.level ix hT path
  let e:={b with pc:=0}
  obtain ⟨f,copy,hf,saved,xx,yy,fm,fi,fr⟩:=publish_pair_center e rfl
  have mem:f.memory=a.memory:=fm.trans bm
  have idx(j:ℕ)(q:j≠190572)(r:j≠190570)(outside:j<190513 ∨ 190517<j):f.indices j=a.indices j:=(fi j q r).trans (bi j outside)
  have rr:WindowReady x h start (sourceKey (cellWidth h) (x i)) f:=by
    refine ⟨(idx _ (by decide) (by decide) (by decide)).trans rdy.dimension,(idx _ (by decide) (by decide) (by decide)).trans rdy.level,
      (idx _ (by decide) (by decide) (by decide)).trans rdy.stride,(idx _ (by decide) (by decide) (by decide)).trans rdy.startAddr,
      (idx _ (by decide) (by decide) (by decide)).trans rdy.depth,(idx _ (by decide) (by decide) (by decide)).trans rdy.leaves,
      (fr _ (by decide)).trans ((br _ (by decide) (by decide)).trans rdy.radix),xx.trans xw,yy.trans yw,?_,?_⟩
    · rw [idx 31 (by decide) (by decide) (by decide)];exact rdy.room
    · rw [mem];exact rdy.stored
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ load hb copy,halted_sequence _ _ _ hf,rr.relocated _,
    saved.trans ((bi _ (by decide)).trans ix),mem,fun j gt=>idx j (by omega) (by omega) (by omega),
    fun j gt=>(fr j (by simp;omega)).trans (br j (by omega) (by omega))⟩
end NLARootBatch.MomentGeometry
end
