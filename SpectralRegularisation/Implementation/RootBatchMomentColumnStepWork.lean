module

public import SpectralRegularisation.Implementation.RootBatchMomentPairFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
def advancePairColumn : List Assignment := [.literal 192430 1,.add 192406 192406 192430]
def pairColumnStep := sequenceProgram writePairMoment (program advancePairColumn)
/-- One literal column step computes and writes the moment, then advances
the actual loop counter. Source and geometry controls have explicit frames. -/
theorem pair_column_step (a : MachineState) (pc : a.pc=0) (n : ℕ)
    (u v : ℕ→ℂ) (labels positions : ℕ→ℕ) (inputs : PairMomentOperands a n u v labels positions) :
    ∃ t f,execute pairColumnStep t a=some f ∧ Halted pairColumnStep f ∧
      t≤(∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+109 ∧
      f.indices 31=a.indices 31+4*n+2 ∧ f.indices 192406=a.indices 192406+1 ∧
      NLAPolynomialDegree.readComplex f.memory (pairMomentAddress a) 0=
        (8:ℂ)*(∑ i∈Finset.range n,star (u i)*v i) ∧
      (∀ x,x<a.indices 31 → x≠pairMomentAddress a → x≠pairMomentAddress a+1 → f.memory x=a.memory x) ∧
      (∀ k,pairMomentIndexPrivate (some k)=false → k≠192406 → k≠192430 → f.indices k=a.indices k) ∧
      (∀ k,momentArenaRealPrivate (some k)=false → f.registers k=a.registers k) := by
  obtain ⟨t,b,ex,hb,time,front,_,dataValue,mem⟩ := write_pair_moment a pc n u v labels positions inputs
  obtain ⟨ix,re⟩ := pair_moment_frames ex
  let c := {b with pc:=0}
  obtain ⟨next,hn,_⟩ := program_correct advancePairColumn c rfl
  let f := relocateState writePairMoment.length (run advancePairColumn c)
  have fi (k : ℕ) (hk : k≠192406) (hs : k≠192430) : f.indices k=b.indices k := by
    change (run advancePairColumn c).indices k=c.indices k
    simp [advancePairColumn,run,applyAssignment,destination,value,Function.update_apply,hk,hs]
  have fm : f.memory=b.memory := run_memory _ _
  refine ⟨t+1+2,f,execute_sequence _ _ _ _ _ _ _ ex hb next,halted_sequence _ _ _ hn,
    by omega,(fi 31 (by decide) (by decide)).trans front,?_,?_,?_,?_,?_⟩
  · change (run advancePairColumn c).indices 192406=a.indices 192406+1
    simp [advancePairColumn,run,applyAssignment,destination,value,c,
      ix 192406 (by decide +kernel)]
  · rw [fm];exact dataValue
  · intro x hx h0 h1
    exact (congrFun fm x).trans (mem x hx h0 h1)
  · intro k outside hk hs
    exact (fi k hk hs).trans (ix k outside)
  · intro k outside
    exact (congrFun (run_reals advancePairColumn c) k).trans (re k outside)
#print axioms pair_column_step
end NLARootBatch.MomentConstruction
end
