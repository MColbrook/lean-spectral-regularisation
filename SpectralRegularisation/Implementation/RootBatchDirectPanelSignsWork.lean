module

public import SpectralRegularisation.Implementation.RootBatchGatherSignsWork
public import SpectralRegularisation.Implementation.RootBatchSaveSelectedDirectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Gather
def selectedSignArgs : List Assignment:=[.literal 176996 0,.add 0 177004 176996,.add 12 177003 176996,
  .add 24 177005 176996,.add 25 177006 176996,.add 26 176996 176996,.add 110900 177002 176996]
def selectedPanelSigns:=sequenceProgram (program selectedSignArgs) shiftedSignsCode
def panelRow {n m : ℕ} (a : MachineState) (left : Bool) (i : Fin m) (j : Fin n) : ℂ:=
  NLAPolynomialDegree.readComplex a.memory (a.indices (directionPanel left)) (n*i.val+j.val)

/-- The sign program reads the m rows directly where the selected-target
reconstruction wrote them. There is no all-target direction panel. -/
theorem signs_from_selected_panels (a : MachineState) (pc : a.pc=0) (m n : ℕ) (hm : 1≤m) (hn : 1≤n)
    (dim : a.indices 177003=n) (cnt : a.indices 177004=m)
    (l : a.indices 177005=leftBase n m) (r : a.indices 177006=rightBase n m)
    (lp : a.indices 177001=a.indices 177002+leftBase n m) (rp : a.indices 177000=a.indices 177002+rightBase n m)
    (positiveL : ∀ i : Fin m,0<∑ j : Fin n,Complex.normSq (panelRow a true i j))
    (positiveR : ∀ i : Fin m,0<∑ j : Fin n,Complex.normSq (panelRow a false i j)) :
    ∃ k t logic f,execute selectedPanelSigns t a=some f ∧ Halted selectedPanelSigns f ∧ t≤3400*n*m+8 ∧
      NLAMemoryBaseCompiler.CoreRel 110900 110901 (a.indices 177002) logic f ∧
      (∀ x,x<a.indices 177002 → f.memory x=a.memory x) ∧
      (∀ x,scaledOutputBase m n+2*n≤x → f.memory (a.indices 177002+x)=a.memory (a.indices 177002+x)) ∧
      ComputedSignDirections (n:=n) true (fun _ : Fin m=>(1:ℝ)) (fun j i=>panelRow a true i j) (fun j i=>panelRow a false i j) logic.memory k :=by
  obtain ⟨setup,hh,_⟩:=program_correct selectedSignArgs a pc
  let c:={run selectedSignArgs a with pc:=0}
  have cfg : c.indices 0=m ∧ c.indices 12=n ∧ c.indices 24=leftBase n m ∧ c.indices 25=rightBase n m ∧
      c.indices 26=0 ∧ c.indices 110900=a.indices 177002:=by simp [c,selectedSignArgs,run,applyAssignment,destination,value,dim,cnt,l,r]
  obtain ⟨cm,cn,cl,cr,z,base⟩:=cfg
  have mem : c.memory=a.memory:=run_memory _ _
  have low:=source_bounds n m
  have conv : ConventionalSignInputs (n:=n) true (fun _ : Fin m=>(1:ℝ)) (panelRow a true) (panelRow a false)
      (leftBase n m) (rightBase n m) 0 (NLAMemoryBaseCompiler.logicalView (a.indices 177002) c):=by
    refine ⟨cm,cn,cl,cr,z,low.1,low.1.trans (by unfold rightBase;omega),by simp,fun _=>rfl,?_,?_⟩
    · intro i j;constructor
      · change c.memory (a.indices 177002+(leftBase n m+2*(n*i.val+j.val)))=a.memory (a.indices 177001+2*(n*i.val+j.val))
        rw [mem,lp,Nat.add_assoc]
      · change c.memory (a.indices 177002+(leftBase n m+2*(n*i.val+j.val)+1))=a.memory (a.indices 177001+2*(n*i.val+j.val)+1)
        rw [mem,lp];congr 1;omega
    · intro i j;constructor
      · change c.memory (a.indices 177002+(rightBase n m+2*(n*i.val+j.val)))=a.memory (a.indices 177000+2*(n*i.val+j.val))
        rw [mem,rp,Nat.add_assoc]
      · change c.memory (a.indices 177002+(rightBase n m+2*(n*i.val+j.val)+1))=a.memory (a.indices 177000+2*(n*i.val+j.val)+1)
        rw [mem,rp];congr 1;omega
  obtain ⟨k,u,logic,f,go,hf,time,rel,early,late,signs⟩:=physical_unit_signs hm hn _ _ _ _ _ c rfl base conv positiveL positiveR
  refine ⟨k,_,logic,_,execute_sequence _ _ _ _ _ _ _ setup hh go,halted_sequence _ _ _ hf,?_,
    ⟨rel.registers,rel.indices,rel.base_value,rel.memory⟩,?_,?_,signs⟩
  · change 7+1+2*u≤_;nlinarith only [time]
  · intro x hx;exact (early x hx).trans (congrFun mem x)
  · intro x hx;exact (late x hx).trans (congrFun mem _)
end NLARootBatch.Packed
end
