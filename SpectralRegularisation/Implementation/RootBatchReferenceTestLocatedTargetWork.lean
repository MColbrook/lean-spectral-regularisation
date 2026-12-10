module

public import SpectralRegularisation.Implementation.RootBatchReferenceClassifyFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceReadRepresentativeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceIndexBranchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFastL1RecordMemory

def occupiedTargetTest:=sequenceProgram readRepresentative classifyRepresentative
def rejectEmpty:Program:=[.indexLiteral 190535 0 1,.halt]
def testLocatedTarget:=IndexTest.code 190436 190360 occupiedTargetTest rejectEmpty
def targetProbeIndexKept (k:ℕ):Prop:=5≤k ∧ k∉[185240,185241,185242,190511,190512] ∧ classifyIndexKept k
def targetProbeRealKept (k:ℕ):Prop:=4≤k ∧ classifyRealKept k
instance (k:ℕ):Decidable (targetProbeIndexKept k):=by unfold targetProbeIndexKept;infer_instance
instance (k:ℕ):Decidable (targetProbeRealKept k):=by unfold targetProbeRealKept;infer_instance
theorem test_located_target {n T h:ℕ} (x:Fin n→ℂ) (z:ℂ) (I:GridKey) (a:MachineState) (pc:a.pc=0)
    (rows:ReadsRows a.memory (a.indices 114352) (sortedCells x h))
    (range:LocatedRange x h I (a.indices 190436) (a.indices 190360))
    (depth:a.indices 190302=T) (level:a.indices 190345=h) (fit:h≤T)
    (path:∀ i,PathWords x T (a.indices 190340) a.memory i) (radix:a.registers 190368=(2:ℝ)^h) (point:pointAt a=z):
    ∃ t f,execute testLocatedTarget t a=some f ∧ Halted testLocatedTarget f ∧ t≤123+11*Nat.clog 2 (n+1) ∧
      (f.indices 190535=1 ↔ I∈acceptedKeys x z T h) ∧ (f.indices 190535=0 ∨ f.indices 190535=1) ∧
      f.memory=a.memory ∧ f.registers 190368=(2:ℝ)^h ∧
      (∀ k,targetProbeIndexKept k → f.indices k=a.indices k) ∧
      ∀ k,targetProbeRealKept k → f.registers k=a.registers k:=by
  classical
  let s:={a with pc:=0}
  by_cases nonempty:a.indices 190436<a.indices 190360
  · obtain ⟨u,b,i,pick,hb,up,idx,key,bm,bi,br⟩:=read_representative x h I s rfl rows range nonempty
    let e:={b with pc:=0}
    have em:e.memory=a.memory:=bm
    have paths:PathWords x T (e.indices 190340) e.memory i:=by
      rw [em,show e.indices 190340=a.indices 190340 from bi 190340 (by decide) (by decide)];exact path i
    have pt:pointAt e=z:=by rw [←point];apply Complex.ext <;> first | exact br 190410 (by decide) | exact br 190411 (by decide)
    obtain ⟨v,g,verify,hg,vc,bit,binary,gm,rg,gi,gr⟩:=classify_representative_frame x i z e rfl
      ((bi 190302 (by decide) (by decide)).trans depth) ((bi 190345 (by decide) (by decide)).trans level)
      idx fit paths ((br 190368 (by decide)).trans radix) pt
    have body:=execute_sequence _ _ _ _ _ _ _ pick hb verify
    have stop:=halted_sequence readRepresentative classifyRepresentative g hg
    obtain ⟨realRun,hf⟩:=IndexTest.take_true 190436 190360 occupiedTargetTest rejectEmpty a _ _ pc nonempty body stop
    rw [key] at bit
    exact ⟨_,_,realRun,hf,by omega,bit,binary,gm.trans bm,rg,fun k q=>(gi k q.2.2).trans (bi k q.1 q.2.1),
      fun k q=>(gr k q.2).trans (br k q.1)⟩
  · let f:={s with pc:=1,indices:=Function.update s.indices 190535 0}
    have no:execute rejectEmpty 1 s=some f:=by simp [s,f,rejectEmpty,execute,step]
    have halted:Halted rejectEmpty f:=rfl
    obtain ⟨realRun,hf⟩:=IndexTest.take_false 190436 190360 occupiedTargetTest rejectEmpty a f 1 pc (Nat.le_of_not_gt nonempty) no halted
    have absent:I∉acceptedKeys x z T h:=by
      intro yes
      obtain ⟨i,_,same⟩:=Finset.mem_image.mp yes
      exact nonempty (range.occupied.mpr ⟨i,same⟩)
    refine ⟨_,_,realRun,hf,by omega,?_,?_,rfl,radix,?_,fun _ _=>rfl⟩
    · change f.indices 190535=1 ↔ _;simp [f,absent]
    · left;change f.indices 190535=0;simp [f]
    · intro k q;change f.indices k=_
      have ne:k≠190535:=by intro eq;subst k;exact q.2.2.2.2 (by decide)
      simp [s,f,Function.update_apply,ne]
end NLARootBatch.MomentGeometry
end
