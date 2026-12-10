module

public import SpectralRegularisation.Implementation.BalancedRecoveryMonomialExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryClusterBackExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Original ordinary metadata/C/fresh arena to the actual cluster factor.
No monomial, translated factor, radius inverse or future execution is input. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryClusterExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryAffineCache NLABalancedRecoveryStageSequence

def clusterProgram (radix : ℕ) : Program :=
  sequenceProgram NLABalancedRecoveryMonomialProgram.monomialProgram
    (NLABalancedRecoveryClusterBackProgram.clusterBackProgram radix)

theorem clusterProgram_correct (radix m parentSource k B : ℕ) (hRadix : 2 ≤ radix)
    (c : ℂ) (s : MachineState) (hpc : s.pc=0) (hm : s.indices 32000=m)
    (hParent : s.indices 32002=parentSource) (hk : s.indices 32009=k)
    (hB : s.indices 32003=B) (hC : centre s=c) :
    ∃ ticks final,execute (clusterProgram radix) ticks s=some final ∧ Halted (clusterProgram radix) final ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+8*(k+1)+47 ∧
      final.indices 32000=m ∧ final.indices 32002=parentSource ∧ final.indices 32009=k ∧
      final.indices 16=B+2*(k+1) ∧
      final.indices 17=NLARootCirclePreparationProgram.workspaceEnd radix k (B+2*(k+1)) ∧
      final.indices 32003=final.indices 17 ∧
      (∀ i<k+1,readComplex final.memory (final.indices 16) i=((X-C c)^k).coeff i) ∧
      ((X-C c)^k).Monic ∧ ((X-C c)^k).natDegree=k ∧ centre final=c ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,3610 ≤ i → i∉NLABalancedRecoveryMonomialProgram.privateIndices →
        i∉NLABalancedRecoveryBackProgram.privateIndices → final.indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tz,u,hZRun,hZHalt,hZClock,hZ0,hZ16,hZ17,hZB,hZWords,hZMem,hZIdx,hZReal⟩:=
    NLABalancedRecoveryMonomialExecution.monomialProgram_correct k B s hpc hk hB
  have hUM : u.indices 32000=m := (hZIdx 32000 (by decide) (by decide)).trans hm
  have hUP : u.indices 32002=parentSource := (hZIdx 32002 (by decide) (by decide)).trans hParent
  have hUK : u.indices 32009=k := (hZIdx 32009 (by decide) (by decide)).trans hk
  have hUC : centre u=c := by
    change (⟨u.registers 6100,u.registers 6101⟩:ℂ)=c
    rw [hZReal 6100 (by decide),hZReal 6101 (by decide)];exact hC
  obtain ⟨tb,v,hBRun,hBHalt,hBClock,hBM,hBP,hBOut,hBFront,hBArena,hBWords,hBMonic,hBDegree,hBC,hBMem,hBIdx,hBReal⟩:=
    NLABalancedRecoveryClusterBackExecution.clusterBackProgram_correct radix m parentSource k B (B+2*(k+1))
      hRadix c le_rfl {u with pc:=0} rfl hUM hUP hUK hZ16 hZ17 hUC hZWords
  have hAll:=execute_sequence NLABalancedRecoveryMonomialProgram.monomialProgram
    (NLABalancedRecoveryClusterBackProgram.clusterBackProgram radix) s u v tz tb hZRun hZHalt hBRun
  let final:=relocateState NLABalancedRecoveryMonomialProgram.monomialProgram.length v
  have hHalt:=halted_sequence NLABalancedRecoveryMonomialProgram.monomialProgram
    (NLABalancedRecoveryClusterBackProgram.clusterBackProgram radix) v hBHalt
  have hFront : B+2*(k+1) ≤ v.indices 17 := by
    rw [hBFront];unfold NLARootCirclePreparationProgram.workspaceEnd;omega
  refine ⟨tz+1+tb,final,hAll,hHalt,?_,hBM,hBP,?_,hBOut,hBFront,hBArena,?_,hBMonic,hBDegree,hBC,?_,?_,?_⟩
  · omega
  · change v.indices 32009=k
    exact (hBIdx 32009 (by decide) (by decide)).trans hUK
  · intro i hi;change readComplex v.memory (v.indices 16) i=_;rw [hBOut];exact hBWords i hi
  · intro x hx;change v.memory x=s.memory x
    change x<B ∨ v.indices 17 ≤ x at hx
    have hxx : x<B+2*(k+1) ∨ v.indices 17 ≤ x := by omega
    rw [hBMem x hxx]
    exact hZMem x (by omega)
  · intro i hi hnZ hnB;change v.indices i=s.indices i
    rw [hBIdx i hi hnB,hZIdx i (by omega) hnZ]
  · intro i hi;change v.registers i=s.registers i
    rw [hBReal i hi,hZReal i (by omega)]

end NLABalancedRecoveryClusterExecution
end
