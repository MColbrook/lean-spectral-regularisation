module

public import SpectralRegularisation.Implementation.RootBatchPhysicalFarRowWork
public import SpectralRegularisation.Implementation.RootBatchExactNearPoleCoordinateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAOrdinaryComplexDotInvariant NLANodewiseQuotient NLAPolynomialDegree

def nearRowArgs : List Assignment := [
  .literal 132654 0,.literal 132656 2,.mul 132661 132656 132752,
  .mul 132663 132661 132755,.add 15 132754 132663,.add 16 132756 132654,
  .add 0 132755 132654,.add 1 132757 132654,.add 17 31 132654,
  .add 132501 132750 132654,.add 132502 132751 132661,
  .add 132662 31 132656,.add 132503 132662 132661]

def exactRowAddr (s : MachineState) := s.indices 132754+2*s.indices 132752*s.indices 132755
def nearRowSum (s : MachineState) : ℂ := ∑ j∈Finset.range (s.indices 132755),
  NLAPolynomialDegree.readComplex s.memory (exactRowAddr s) j*NLAPolynomialDegree.readComplex s.memory (s.indices 132756) (s.indices 132757*j)
def routedNearRow := sequenceProgram (program nearRowArgs) exactSelectedCoordinate

theorem near_row_compute (s : MachineState) (pc : s.pc=0) (z pole : ℂ)
    (zw : complexWord s.memory (s.indices 132750)=z) (pw : complexWord s.memory (poleRowAddr s)=pole)
    (zs : s.indices 132750+2≤s.indices 31) (ps : poleRowAddr s+2≤s.indices 31) (nz : z≠pole) :
    ∃ f,execute routedNearRow (18*s.indices 132755+59) s=some f ∧ Halted routedNearRow f ∧
      complexWord f.memory (farOutputAddr s)=nearRowSum s/(z-pole) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) := by
  obtain ⟨prep,h,_⟩:=program_correct nearRowArgs s pc
  let c:={run nearRowArgs s with pc:=0}
  have p0 : c.indices 0=s.indices 132755:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have p1 : c.indices 1=s.indices 132757:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have p15 : c.indices 15=exactRowAddr s:=by simp [c,run,nearRowArgs,applyAssignment,destination,value,exactRowAddr]
  have p16 : c.indices 16=s.indices 132756:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have p17 : c.indices 17=s.indices 31:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have zn : c.indices 132501=s.indices 132750:=by simp [c,run,nearRowArgs,applyAssignment,destination,value]
  have pn : c.indices 132502=poleRowAddr s:=by simp [c,run,nearRowArgs,applyAssignment,destination,value,poleRowAddr]
  have out : c.indices 132503=farOutputAddr s:=by simp [c,run,nearRowArgs,applyAssignment,destination,value,farOutputAddr]
  have mem : c.memory=s.memory:=run_memory _ _
  obtain ⟨f,ex,done,dot,keep⟩:=exact_selected_coordinate c rfl z pole
    (by rw [zn,mem];exact zw) (by rw [pn,mem];exact pw) nz
    (by rw [zn,p17];exact zs) (by rw [pn,p17];exact ps)
  have vv : prefixValue c (c.indices 0)=nearRowSum s:=by unfold prefixValue nearRowSum;rw [p0,p1,p15,p16,mem]
  rw [out,vv] at dot
  have all:=execute_sequence _ _ _ _ _ _ _ prep h ex
  have tm : nearRowArgs.length+1+(18*c.indices 0+45)=18*s.indices 132755+59:=by rw [p0];change 13+1+_= _;omega
  rw [tm] at all
  refine ⟨_,all,halted_sequence _ _ _ done,dot,?_⟩
  intro x hx;exact (keep x (by rw [p17];exact hx) (by rw [out];unfold farOutputAddr;omega)).trans (congrFun mem x)
end NLARootBatch.Packed
end
