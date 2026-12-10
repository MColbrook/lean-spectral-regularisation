module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadRepresentativeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTestRepresentativeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFinestLeafWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFastL1RecordMemory NLANaturalIndexCode

def saveUnresolvedLeaf:List Assignment:=[.literal 190567 1,.literal 190568 0,
  .sub 190565 190567 190310,.add 190566 185241 190568]
def inspectNonemptyLeaf:=sequenceProgram readRepresentative (sequenceProgram (testRepresentative false) (program saveUnresolvedLeaf))

theorem inspect_nonempty_leaf {n τ:ℕ} (x:Fin n→ℂ) (z:ℂ) (I:GridKey) (a:MachineState) (pc:a.pc=0)
    (rows:ReadsRows a.memory (a.indices 114352) (sortedCells x (τ+14)))
    (range:LocatedRange x (τ+14) I (a.indices 190436) (a.indices 190360))
    (occ:a.indices 190436<a.indices 190360)
    (depth:a.indices 190302=τ+14) (level:a.indices 190345=τ+14)
    (paths:∀ i,PathWords x (τ+14) (a.indices 190340) a.memory i)
    (radix:a.registers 190368=(2:ℝ)^(τ+14)) (point:pointAt a=z)
    (sep:∀ i j:Fin n,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖):
    ∃ (t:ℕ) (f:MachineState) (i:Fin n),execute inspectNonemptyLeaf t a=some f ∧ Halted inspectNonemptyLeaf f ∧
      t≤67+11*Nat.clog 2 (n+1) ∧ f.indices 190566=i.val ∧ sourceKey (cellWidth (τ+14)) (x i)=I ∧
      (∀ j:Fin n,sourceKey (cellWidth (τ+14)) (x j)=I → j=i) ∧
      (f.indices 190565=1 ↔ firstFar z (x i) (τ+14)=none) ∧ (f.indices 190565=0 ∨ f.indices 190565=1) ∧
      f.memory=a.memory ∧ (∀ q,190568<q → f.indices q=a.indices q) ∧ ∀ q,190568<q → f.registers q=a.registers q:=by
  classical
  obtain ⟨t,b,i,read,hb,tc,ord,key,bm,bi,br⟩:=read_representative x (τ+14) I a pc rows range occ
  let e:={b with pc:=0}
  have ep:PathWords x (τ+14) (e.indices 190340) e.memory i:=by
    change PathWords x _ (b.indices 190340) b.memory i;rw [bm,bi _ (by decide) (by decide)];exact paths i
  have pt:pointAt e=z:=by rw [←point];apply Complex.ext <;> first | exact br 190410 (by decide) | exact br 190411 (by decide)
  obtain ⟨g,go,hg,far,gm,gi,gr⟩:=test_representative x false i z e rfl
    ((bi _ (by decide) (by decide)).trans depth) ((bi _ (by decide) (by decide)).trans level) ord le_rfl ep ((br _ (by decide)).trans radix) pt
  let e':={g with pc:=0}
  obtain ⟨save,hs,_⟩:=program_correct saveUnresolvedLeaf e' rfl
  let f:=run saveUnresolvedLeaf e'
  have mark:f.indices 190565=1-e'.indices 190310 ∧ f.indices 190566=e'.indices 185241:=by simp [f,saveUnresolvedLeaf,run,applyAssignment,destination,value]
  have fg:e'.indices 190310=(if NLARootBatch.MomentGeometry.far z (x i) (τ+14) then 1 else 0):=by
    by_cases yes:NLARootBatch.MomentGeometry.far z (x i) (τ+14)
    · have yes':=yes;unfold NLARootBatch.MomentGeometry.far at yes';simpa [e',yes,yes'] using far
    · have no':=yes;simp only [NLARootBatch.MomentGeometry.far] at no';simpa [e',yes,no'] using far
  have flag:(f.indices 190565=1 ↔ firstFar z (x i) (τ+14)=none) ∧ (f.indices 190565=0 ∨ f.indices 190565=1):=by
    rw [mark.1,fg,no_far_at_finest];by_cases yes:NLARootBatch.MomentGeometry.far z (x i) (τ+14) <;> simp [yes]
  refine ⟨_,_,i,execute_sequence _ _ _ _ _ _ _ read hb (execute_sequence _ _ _ _ _ _ _ go hg save),
    halted_sequence _ _ _ (halted_sequence _ _ _ hs),?_,mark.2.trans ((gi _ (by decide) (by decide)).trans ord),key,
    fun other same=>finest_cell_unique x sep (same.trans key.symm),flag.1,flag.2,(run_memory _ _).trans (gm.trans bm),?_,?_⟩
  · change t+1+(41+1+4)≤_;omega
  · intro q gt
    have same:f.indices q=g.indices q:=by simp [f,e',saveUnresolvedLeaf,run,applyAssignment,destination,value,Function.update_apply,show q≠190565 by omega,show q≠190566 by omega,show q≠190567 by omega,show q≠190568 by omega]
    exact same.trans ((gi q (by omega) (by omega)).trans (bi q (by omega) (by simp;omega)))
  · intro q gt;exact (congrFun (run_reals saveUnresolvedLeaf e') q).trans ((gr q (by omega) (by simp;omega)).trans (br q (by omega)))
end NLARootBatch.MomentGeometry
end
