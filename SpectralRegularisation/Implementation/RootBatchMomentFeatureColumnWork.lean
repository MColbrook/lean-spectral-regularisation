module

public import SpectralRegularisation.Implementation.RootTerminalGatherWork
public import SpectralRegularisation.Implementation.RootBatchMomentResidentTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootTerminalNominal
open NLARootBatch.Packed
def featureColumnArgs : List Assignment := [
  .literal 191120 0,.literal 191121 2,.add 129000 185203 191120,
  .mul 191122 191112 191121,.add 129001 191110 191122,.add 129004 191111 191120,
  .mul 191123 191111 191121,.add 129002 31 191123,.add 132790 129002 191120,
  .mul 191124 185203 191121,.add 31 129002 191124]
def featureColumn := sequenceProgram (program featureColumnArgs) gatherProgram
/-- Reuse the checked strided gather. A small unused gap ensures its
separation condition even when the source matrix ends at the old frontier. -/
theorem gather_feature_column (a : MachineState) (pc : a.pc=0) (rows width column : ℕ)
    (rh : a.indices 185203=rows) (wh : a.indices 191111=width) (ch : a.indices 191112=column)
    (valid : column<width) (span : a.indices 191110+2*(rows*width)≤a.indices 31) :
    ∃ t f,execute featureColumn t a=some f ∧ Halted featureColumn f ∧ t≤28*rows+45 ∧
      f.indices 132790=a.indices 31+2*width ∧ f.indices 31=a.indices 31+2*width+2*rows ∧
      (∀ i,i<rows → NLAPolynomialDegree.readComplex f.memory (f.indices 132790) i=
        NLAPolynomialDegree.readComplex a.memory (a.indices 191110) (i*width+column)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,132700≤k → k≠132790 → k<191120 ∨ 191125≤k → f.indices k=a.indices k) ∧
      (∀ k,132700≤k → f.registers k=a.registers k) := by
  obtain ⟨setup,hs,_⟩ := program_correct featureColumnArgs a pc
  let c := {run featureColumnArgs a with pc:=0}
  have cfg : c.indices 129000=rows ∧ c.indices 129001=a.indices 191110+2*column ∧
      c.indices 129004=width ∧ c.indices 129002=a.indices 31+2*width ∧
      c.indices 132790=a.indices 31+2*width ∧ c.indices 31=a.indices 31+2*width+2*rows := by
    simp [c,featureColumnArgs,run,applyAssignment,destination,NLANaturalIndexCode.value,rh,wh,ch,Nat.mul_comm]
  rcases cfg with ⟨cn,cs,cw,cd,ci,ct⟩
  have cm : c.memory=a.memory := run_memory _ _
  obtain ⟨t,g,copy,hg,cost,words,mem,ix,re⟩ := gather_correct c rfl (by rw [cw];omega)
    (by rw [cs,cn,cw,cd];nlinarith)
  have gp : g.indices 132790=a.indices 31+2*width := (ix _ (by decide)).trans ci
  have gf : g.indices 31=c.indices 31 := by
    apply execute_keeps_index _ _ _ _ _ _ copy
    unfold programKeepsIndex
    decide +kernel
  let f := relocateState (program featureColumnArgs).length g
  refine ⟨11+1+t,f,execute_sequence _ _ _ _ _ _ _ setup hs copy,halted_sequence _ _ _ hg,
    by rw [cn] at cost;omega,gp,gf.trans ct,?_,?_,?_,?_⟩
  · intro i hi
    change NLAPolynomialDegree.readComplex g.memory (g.indices 132790) i=_
    rw [show g.indices 132790=c.indices 129002 from gp.trans cd.symm,words i (cn ▸ hi),cs,cw,cm]
    apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex] <;> congr 1 <;> ring
  · intro x hx
    exact (mem x (Or.inl (by rw [cd];omega))).trans (congrFun cm x)
  · intro k hk hp out
    apply (ix k (by omega)).trans
    change (run featureColumnArgs a).indices k=a.indices k
    apply run_index_outside
    intro instruction member equal
    simp only [featureColumnArgs,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] at equal <;> omega
  · intro k hk
    exact (re k (by omega)).trans (congrFun (run_reals featureColumnArgs a) k)
#print axioms gather_feature_column
end NLARootBatch.MomentConstruction
end
