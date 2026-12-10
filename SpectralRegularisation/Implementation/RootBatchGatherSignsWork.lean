module

public import SpectralRegularisation.Implementation.RootBatchGatherExecutionWork
public import SpectralRegularisation.Implementation.RootBatchGatherPortsWork

@[expose] public section

/-! Complete execution from the squared-score array and the two full
cofactor matrices to the returned sign words for the actual first m
eligible labels. The scan, row copies, ABI preparation, and translated
two-pass sign program are all charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def observation (a : MachineState) (ptr : ℕ) (i : Fin (a.indices 107700)) (j : Fin (a.indices 0)) :=
  NLAPolynomialDegree.readComplex a.memory ptr (a.indices 0*((selectedRows a).getD i.val 0)+j.val)

def gatheredSigns := sequenceProgram gatherCode (sequenceProgram (program signArgs) shiftedSignsCode)

theorem gather_signs (a : MachineState) (pc : a.pc=0)
    (hm : 1≤a.indices 107700) (hn : 1≤a.indices 0)
    (ls : a.indices 113611+2*a.indices 0*a.indices 0≤a.indices 31)
    (rs : a.indices 113612+2*a.indices 0*a.indices 0≤a.indices 31)
    (scores : a.indices 114011+2*a.indices 0≤a.indices 31)
    (len : (selectedRows a).length=a.indices 107700)
    (lp : ∀ i,0<∑ j,Complex.normSq (observation a (a.indices 113611) i j))
    (rp : ∀ i,0<∑ j,Complex.normSq (observation a (a.indices 113612) i j)) :
    ∃ k ticks logic f,execute gatheredSigns ticks a=some f ∧ Halted gatheredSigns f ∧
      ticks≤8*a.indices 0+(3424*a.indices 0+33)*a.indices 107700+33 ∧
      NLAMemoryBaseCompiler.CoreRel 110900 110901 (a.indices 31) logic f ∧
      (∀ x,x<a.indices 31→ f.memory x=a.memory x) ∧
      ComputedSignDirections true (fun _ : Fin (a.indices 107700)=>(1:ℝ))
        (fun j i=>observation a (a.indices 113611) i j) (fun j i=>observation a (a.indices 113612) i j) logic.memory k := by
  obtain ⟨t,c,ec,hc,tc,pr,_,_,lw,rw0,pre⟩:=gather_rows a pc ls rs scores
  let d:=signState {c with pc:=0}
  obtain ⟨ed,hd,_⟩:=program_correct signArgs {c with pc:=0} rfl
  have ports:=sign_ports pr pc
  let e:={d with pc:=0}
  have mem : e.memory=c.memory:=run_memory _ _
  have low:=source_bounds (a.indices 0) (a.indices 107700)
  have conv : ConventionalSignInputs true (fun _ : Fin (a.indices 107700)=>(1:ℝ))
      (observation a (a.indices 113611)) (observation a (a.indices 113612))
      (leftBase (a.indices 0) (a.indices 107700)) (rightBase (a.indices 0) (a.indices 107700)) 0
      (NLAMemoryBaseCompiler.logicalView (a.indices 31) e):=by
    refine ⟨ports.m,ports.n,ports.left,ports.right,ports.w,low.1,?_,by simp,fun _=>rfl,?_,?_⟩
    · exact low.1.trans (by unfold rightBase;omega)
    · exact row_words (s:=e) (mem.symm ▸ lw) len
    · exact row_words (s:=e) (mem.symm ▸ rw0) len
  obtain ⟨k,u,logic,f,ex,hx,ub,rel,early,_,sigs⟩:=physical_unit_signs hm hn
    (observation a (a.indices 113611)) (observation a (a.indices 113612)) _ _ _ e rfl ports.arena conv lp rp
  have sub:=execute_sequence (program signArgs) shiftedSignsCode {c with pc:=0} d f signArgs.length (2*u) ed hd ex
  have sh:=halted_sequence (program signArgs) shiftedSignsCode f hx
  have all:=execute_sequence gatherCode _ a c _ t _ ec hc sub
  refine ⟨k,_,logic,_,all,halted_sequence _ _ _ sh,?_,⟨rel.registers,rel.indices,rel.base_value,rel.memory⟩,?_,sigs⟩
  · rw [len] at tc
    change t+1+(7+1+2*u)≤_
    nlinarith only [tc,ub]
  · intro x hx0
    exact (early x hx0).trans ((congrFun mem x).trans (pre x hx0))

end NLARootBatch.Gather
end
