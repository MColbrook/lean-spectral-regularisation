module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadNaturalFieldWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishedWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode

def fetchFeatureLabels(side:Bool):Program:=sequenceProgram (program (routeCellRecord side))
  (sequenceProgram (readNaturalField 133005 2 190482) (readNaturalField 133005 3 190483))
def featureLabelsKept(q:ℕ):Prop:=5≤q ∧ q∉[133005,190527,190528,190529,185240,185241,185242,192304,190482,190483]
instance(q:ℕ):Decidable (featureLabelsKept q):=inferInstanceAs (Decidable (_ ∧ _))

theorem fetch_feature_labels {n d p floor top h:ℕ} (side:Bool) (x:Fin (n-d)→ℂ) (j:Fin (n-d)) (R:ℕ→ℕ→ℂ)
    (a:MachineState) (pc:a.pc=0) (win:PublishedWindow p floor (recordOf side a) top x h j R a.memory):
    ∃ t f,execute (fetchFeatureLabels side) t a=some f ∧ Halted (fetchFeatureLabels side) f ∧
      t≤48+11*Nat.clog 2 (win.colPtr+1)+11*Nat.clog 2 (win.cols.length+1) ∧
      f.indices 190482=win.colPtr ∧ f.indices 190483=win.cols.length ∧ f.memory=a.memory ∧
      (∀ q,featureLabelsKept q → f.indices q=a.indices q) ∧ ∀ q,4≤q → f.registers q=a.registers q:=by
  obtain ⟨arg,hb,ptr,_,bm,br,bi⟩:=route_cell_record side a pc
  let b:={run (routeCellRecord side) a with pc:=0}
  have bp:b.indices 133005=recordOf side a:=ptr
  have w0:a.memory (recordOf side a+2)=(win.colPtr:ℝ):=win.packed.fields (2,190482) (by decide)
  have w1:a.memory (recordOf side a+3)=(win.cols.length:ℝ):=win.packed.fields (3,132701) (by decide)
  have word:b.memory (b.indices 133005+2)=(win.colPtr:ℝ):=by rw [bp,show b.memory=a.memory from bm];exact w0
  obtain ⟨u,g,go,hg,uc,cptr,gm,gi,gr⟩:=read_natural_field 133005 2 190482 win.colPtr (by decide) b rfl word
  let e:={g with pc:=0}
  have gp:e.indices 133005=recordOf side a:=(gi _ (by decide) (by decide)).trans bp
  have word2:e.memory (e.indices 133005+3)=(win.cols.length:ℝ):=by rw [gp,show e.memory=a.memory from gm.trans bm];exact w1
  obtain ⟨v,f,read,hf,vc,size,fm,fi,fr⟩:=read_natural_field 133005 3 190483 win.cols.length (by decide) e rfl word2
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ arg hb (execute_sequence _ _ _ _ _ _ _ go hg read),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,(fi _ (by decide) (by decide)).trans cptr,size,
    fm.trans (gm.trans bm),?_,fun q lo=>(fr q lo).trans ((gr q lo).trans (congrFun br q))⟩
  · change 6+1+(u+1+v)≤_;omega
  · intro q keep;have ok:=keep.2;simp at ok
    exact (fi q keep.1 (by simp;tauto)).trans ((gi q keep.1 (by simp;tauto)).trans (bi q (by simp;tauto)))
end NLARootBatch.MomentGeometry
end
