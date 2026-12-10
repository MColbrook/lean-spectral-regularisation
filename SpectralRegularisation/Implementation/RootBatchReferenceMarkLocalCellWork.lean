module

public import SpectralRegularisation.Implementation.RootBatchReferenceLocalCellAcceptanceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTestCellCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation
def markLocalCell:Program:=[.indexLiteral 190532 0 1,.indexBranchLT 190532 190310 2 5,
  .indexBranchLT 190532 190345 3 4,.indexBranchLT 190532 190534 5 4,
  .indexLiteral 190535 1 6,.indexLiteral 190535 0 6,.halt]
def localMark (a:MachineState) (flag:ℕ):MachineState:=
  {a with pc:=6,indices:=Function.update (Function.update a.indices 190532 0) 190535 flag}
theorem mark_local_cell {n:ℕ} (x:Fin n→ℂ) (i:Fin n) (z:ℂ) (h T:ℕ) (a:MachineState) (pc:a.pc=0)
    (level:a.indices 190345=h) (fit:h≤T) (child:a.indices 190310=(if 8*cellWidth h<‖z-cellCenter (cellWidth h) (sourceKey (cellWidth h) (x i))‖ then 1 else 0))
    (parent:a.indices 190534=(if 8*cellWidth (h-1)<‖z-cellCenter (cellWidth (h-1)) (sourceKey (cellWidth (h-1)) (x i))‖ then 1 else 0)):
    ∃ t f,execute markLocalCell t a=some f ∧ Halted markLocalCell f ∧ t≤5 ∧
      (f.indices 190535=1 ↔ sourceKey (cellWidth h) (x i)∈acceptedKeys x z T h) ∧
      (f.indices 190535=0 ∨ f.indices 190535=1) ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,k≠190532 → k≠190535 → f.indices k=a.indices k:=by
  classical
  change a.indices 190310=(if far z (x i) h then 1 else 0) at child
  change a.indices 190534=(if far z (x i) (h-1) then 1 else 0) at parent
  have run:∃ u v,execute markLocalCell u a=some (localMark a v) ∧ u≤5 ∧ (v=0 ∨ v=1) ∧
      (v=1 ↔ sourceKey (cellWidth h) (x i)∈acceptedKeys x z T h):=by
    by_cases ch:far z (x i) h
    · by_cases atZero:h=0
      · have cc:a.indices 190310=1:=by simpa [ch] using child
        have ch0:far z (x i) 0:=by simpa only [atZero] using ch
        refine ⟨4,1,?_,by decide,by simp,?_⟩
        · simp [execute,step,markLocalCell,pc,cc,level,atZero,localMark,Function.update_apply]
        · simp [local_key_acceptance,fit,ch0,atZero]
      · have positive:0<h:=by omega
        by_cases pr:far z (x i) (h-1)
        · refine ⟨5,0,?_,le_rfl,by simp,?_⟩
          · simp [execute,step,markLocalCell,pc,child,ch,level,positive,parent,pr,localMark,Function.update_apply]
          · simp [local_key_acceptance,fit,ch,atZero,pr]
        · refine ⟨5,1,?_,le_rfl,by simp,?_⟩
          · simp [execute,step,markLocalCell,pc,child,ch,level,positive,parent,pr,localMark,Function.update_apply]
          · simp [local_key_acceptance,fit,ch,atZero,pr]
    · refine ⟨3,0,?_,by decide,by simp,?_⟩
      · simp [execute,step,markLocalCell,pc,child,ch,localMark,Function.update_apply]
      · simp [local_key_acceptance,ch]
  obtain ⟨u,v,ex,up,binary,bit⟩:=run
  exact ⟨u,_,ex,rfl,up,by simpa [localMark] using bit,by simpa [localMark] using binary,rfl,rfl,
    by intro k old fresh;simp [localMark,Function.update_apply,old,fresh]⟩
end NLARootBatch.MomentGeometry
end
