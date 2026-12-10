module

public import SpectralRegularisation.Implementation.RootBatchReferenceRepresentativePathWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def testRepresentative (parent:Bool):Program:=sequenceProgram (loadSourceTestKeys parent) testCellKey
theorem test_representative {n T h:ℕ} (x:Fin n→ℂ) (parent:Bool) (i:Fin n) (z:ℂ)
    (a:MachineState) (pc:a.pc=0) (depth:a.indices 190302=T) (level:a.indices 190345=h)
    (ord:a.indices 185241=i.val) (fit:h≤T) (path:PathWords x T (a.indices 190340) a.memory i)
    (radix:a.registers 190368=(2:ℝ)^(if parent then h-1 else h)) (point:pointAt a=z):
    let j:=if parent then h-1 else h
    let I:=sourceKey (cellWidth j) (x i)
    ∃ f,execute (testRepresentative parent) 41 a=some f ∧ Halted (testRepresentative parent) f ∧
      f.indices 190310=(if 8*cellWidth j<‖z-cellCenter (cellWidth j) I‖ then 1 else 0) ∧ f.memory=a.memory ∧
      (∀ k,k≠190310 → (k<190513 ∨ 190517<k) → f.indices k=a.indices k) ∧
      ∀ k,(k<190310 ∨ 190319<k) → k∉[190412,190413,190414,190442,190440,190441] → f.registers k=a.registers k:=by
  intro j I
  obtain ⟨b,load,hb,xx,yy,bm,bi,br⟩:=load_source_test_keys x parent i a pc depth level ord fit path
  let e:={b with pc:=0}
  have pt:pointAt e=z:=by
    rw [←point];apply Complex.ext
    · exact br 190410 (by decide) (by decide)
    · exact br 190411 (by decide) (by decide)
  obtain ⟨f,test,hf,flag,mem,ix,re⟩:=test_cell_key e rfl I j z pt ((br 190368 (by decide) (by decide)).trans radix) xx yy
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ load hb test,halted_sequence _ _ _ hf,flag,mem.trans bm,
    fun k small outside=>(ix k small).trans (bi k outside),?_⟩
  intro k interval good;simp at good
  exact (re k interval (by simp;tauto)).trans (br k (by tauto) (by tauto))
end NLARootBatch.MomentGeometry
end
