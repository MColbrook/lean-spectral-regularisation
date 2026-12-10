module

public import SpectralRegularisation.Implementation.BalancedRecoveryClusterBackProgramWork
public import SpectralRegularisation.Implementation.BalancedRecoveryBackIdentityWork

@[expose] public section

/-! Actual cluster monomial words to original-coordinate(X-C)^k words. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryClusterBackExecution
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLABalancedRecoveryAffineCache NLABalancedRecoveryClusterBackProgram

theorem clusterBackProgram_correct (radix m parentSource k source arena : ℕ) (hRadix : 2 ≤ radix)
    (c : ℂ) (hSeparate : source+2*(k+1) ≤ arena) (s : MachineState) (hpc : s.pc=0)
    (hm : s.indices 32000=m) (hParent : s.indices 32002=parentSource) (hk : s.indices 32009=k)
    (hSource : s.indices 16=source) (hArena : s.indices 17=arena) (hC : centre s=c)
    (hWords : ∀ i<k+1,NLAPolynomialDegree.readComplex s.memory source i=(X^k:ℂ[X]).coeff i) :
    ∃ ticks final,execute (clusterBackProgram radix) ticks s=some final ∧ Halted (clusterBackProgram radix) final ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+21 ∧
      final.indices 32000=m ∧ final.indices 32002=parentSource ∧ final.indices 16=arena ∧
      final.indices 17=NLARootCirclePreparationProgram.workspaceEnd radix k arena ∧
      final.indices 32003=final.indices 17 ∧
      (∀ i<k+1,NLAPolynomialDegree.readComplex final.memory arena i=((X-C c)^k).coeff i) ∧
      ((X-C c)^k).Monic ∧ ((X-C c)^k).natDegree=k ∧ centre final=c ∧
      (∀ x,x<arena ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,3610 ≤ i → i∉NLABalancedRecoveryBackProgram.privateIndices → final.indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=s.registers i) := by
  let a:=run NLABalancedRecoveryBackProgram.setupAssignments {s with pc:=0}
  obtain ⟨ha48,ha47,haM,haS,haA,haMem,haReal⟩:=NLABalancedRecoveryBackProgram.setup_values m parentSource k source arena s hm hParent hk hSource hArena
  obtain ⟨haRun,haHalt,_⟩:=program_correct NLABalancedRecoveryBackProgram.setupAssignments {s with pc:=0} rfl
  let b:=negatedRadius {a with pc:=0}
  obtain ⟨hbRun,hbHalt,hbMem,hbIdx,hbCentre,hbR,hbReal⟩:=negateRadius_correct {a with pc:=0} rfl
  have haC : centre {a with pc:=0}=c := by change (⟨a.registers 6100,a.registers 6101⟩:ℂ)=c;rw [haReal];exact hC
  have hbC : centre b=-c := by rw [hbCentre,haC]
  have hbM : b.indices 32000=k := by rw [hbIdx];exact haM
  have hbS : b.indices 32002=source := by rw [hbIdx];exact haS
  have hbA : b.indices 32003=arena := by rw [hbIdx];exact haA
  have hbW : ∀ i<k+1,NLAPolynomialDegree.readComplex b.memory source i=(X^k:ℂ[X]).coeff i := by
    intro i hi;rw [hbMem,haMem];exact hWords i hi
  obtain ⟨tf,v,hvRun,hvHalt,hvPC,hvClock,hv⟩:=
    NLARootCirclePreparationExecution.preparationProgram_correct radix k source arena hRadix (X^k) (-c) 1
      (by norm_num) ((monic_X:Monic (X:ℂ[X])).pow k) (by simp) hSeparate
      {b with pc:=0} rfl hbM hbS hbA hbC hbR hbW
  let w:=negated {v with pc:=0}
  obtain ⟨hwRun,hwHalt,hwMem,hwIdx,hwCentre,hwReal⟩:=negate_correct {v with pc:=0} rfl
  have hv48 : v.indices 32048=m := by rw [hv.index_frame 32048 (by decide) (by decide),hbIdx];exact ha48
  have hv47 : v.indices 32047=parentSource := by rw [hv.index_frame 32047 (by decide) (by decide),hbIdx];exact ha47
  have hw48 : w.indices 32048=m := by rw [hwIdx];exact hv48
  have hw47 : w.indices 32047=parentSource := by rw [hwIdx];exact hv47
  let z:=run NLABalancedRecoveryBackProgram.restoreAssignments {w with pc:=0}
  obtain ⟨hzM,hzP,hzMem,hzReal,hz16,hz17,hzA⟩:=NLABalancedRecoveryBackProgram.restore_values m parentSource w hw48 hw47
  obtain ⟨hzRun,hzHalt,_⟩:=program_correct NLABalancedRecoveryBackProgram.restoreAssignments {w with pc:=0} rfl
  have hTrace : ChainExecution (sources radix) s (6+1+(4+1+(tf+1+(3+1+(3+1+0))))) z := by
    exact ChainExecution.cons _ _ _ _ _ _ _ (by simpa [NLABalancedRecoveryBackProgram.setupAssignments] using haRun) haHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hbRun hbHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hvRun hvHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hwRun hwHalt
      (ChainExecution.cons _ _ _ _ _ _ _ (by simpa [NLABalancedRecoveryBackProgram.restoreAssignments] using hzRun) hzHalt (ChainExecution.nil z)))))
  let final:MachineState:={z with pc:=size radix}
  have hRun:=clusterBack_trace_executes radix s z _ hTrace
  have hs0 : {s with pc:=0}=s := by rw [←hpc]
  rw [hs0] at hRun
  have hvC : centre v=-c := by
    change (⟨v.registers 6100,v.registers 6101⟩:ℂ)=-c
    rw [hv.circle_frame 6100 (by simp),hv.circle_frame 6101 (by simp)];exact hbC
  have hwC : centre w=c := by rw [hwCentre];change -centre v=c;rw [hvC,neg_neg]
  have hModel:=NLABalancedRecoveryBackIdentity.normalizedMonomial_cluster k c
  refine ⟨_,final,hRun,clusterBack_halted radix final rfl,?_,hzM,hzP,?_,?_,?_,?_,
    (monic_X_sub_C c).pow k,by simp,?_,?_,?_,?_⟩
  · omega
  · rw [hz16,hwIdx];exact hv.output_arg
  · rw [hz17,hwIdx];exact hv.frontier_arg
  · change z.indices 32003=z.indices 17
    rw [hzA,hz17,hwIdx,hv.arena_arg,hv.frontier_arg]
  · intro i hi;change NLAPolynomialDegree.readComplex z.memory arena i=_
    rw [hzMem,hwMem]
    simpa only [hModel] using hv.normal_words i hi
  · change (⟨z.registers 6100,z.registers 6101⟩:ℂ)=c;rw [hzReal];exact hwC
  · intro x hx;change z.memory x=s.memory x
    change x<arena ∨ z.indices 17 ≤ x at hx
    have hzFront : z.indices 17=NLARootCirclePreparationProgram.workspaceEnd radix k arena := by
      rw [hz17,hwIdx]
      exact hv.frontier_arg
    have hx' : x<arena ∨ NLARootCirclePreparationProgram.workspaceEnd radix k arena ≤ x := by
      simpa only [hzFront] using hx
    rw [hzMem,hwMem,hv.memory_frame x hx',hbMem,haMem]
  · intro i hi hn;change z.indices i=s.indices i
    have hnRoot : i∉NLARootCirclePreparationData.indexScratch := by
      have h:=hn
      simp only [NLABalancedRecoveryBackProgram.privateIndices,List.mem_append,not_or] at h
      exact h.1
    rw [NLABalancedRecoveryBackProgram.assignment_frame _ (Or.inr rfl) _ i hn,hwIdx,
      hv.index_frame i hi hnRoot,hbIdx,NLABalancedRecoveryBackProgram.assignment_frame _ (Or.inl rfl) _ i hn]
  · intro i hi;change z.registers i=s.registers i
    have hn1 : i∉[6100,6101] := by simp only [List.mem_cons,List.not_mem_nil,or_false];omega
    have hn2 : i∉[6100,6101,6102] := by simp only [List.mem_cons,List.not_mem_nil,or_false];omega
    rw [hzReal,hwReal i (by omega) hn1,hv.real_frame i hi,hbReal i (by omega) hn2,haReal]

end NLABalancedRecoveryClusterBackExecution
end
