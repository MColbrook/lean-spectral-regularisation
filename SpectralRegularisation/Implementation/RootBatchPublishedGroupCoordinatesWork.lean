module

public import SpectralRegularisation.Implementation.RootBatchMeasuredComplexGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient NLANaturalIndexCode

def publishGroupArgs : List Assignment := [.literal 132680 2,.add 132790 31 132680,.mul 132681 132680 132701,.add 31 132790 132681]
def publishedGroup := sequenceProgram measuredGroupProgram (program publishGroupArgs)

theorem publish_group_coordinates {N b rows w r : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N b rows w mat) (n2 : 2≤N)
    (z : ℂ) (poles : ℕ→ℂ) (original : OriginalNumeratorRows a rows w mat z poles)
    (rawWidth : a.indices 132755=r) (start : a.indices 132752=0) (one : a.indices 132758=1)
    (scale : a.registers 132734=groupScale b) (nz : ∀ i<rows,z≠poles i)
    (spacing : ∀ i<rows,∀ j<rows,i≠j → (groupScale b)⁻¹≤‖poles i-poles j‖) :
    ∃ t f,execute publishedGroup t a=some f ∧ Halted publishedGroup f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+84*rows+18*r+7 ∧
      f.indices 132790=a.indices 31+4*(w+rows)+2 ∧ f.indices 31=f.indices 132790+2*rows ∧
      (∀ i<rows,‖complexWord f.memory (f.indices 132790+2*i)-
        trueComplexProduct a w mat i/(z-poles i)‖≤1/(1000000*(N:ℝ)^12)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨t,b,run,h,clock,front,height,results,old⟩:=measured_group_coordinates a pc scene n2 z poles original rawWidth start one scale nz spacing
  let c:={b with pc:=0}
  obtain ⟨ex,hh,_⟩:=program_correct publishGroupArgs c rfl
  have addr : (NLANaturalIndexCode.run publishGroupArgs c).indices 132790=a.indices 31+4*(w+rows)+2:=by
    simp [c,NLANaturalIndexCode.run,publishGroupArgs,applyAssignment,destination,value,front]
  have top : (NLANaturalIndexCode.run publishGroupArgs c).indices 31=(NLANaturalIndexCode.run publishGroupArgs c).indices 132790+2*rows:=by
    simp [c,NLANaturalIndexCode.run,publishGroupArgs,applyAssignment,destination,value,height]
  have mem : (NLANaturalIndexCode.run publishGroupArgs c).memory=b.memory:=run_memory _ _
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ run h ex,halted_sequence _ _ _ hh,?_,addr,top,?_,?_⟩
  · change t+1+4≤_;omega
  · intro i hi
    change ‖complexWord (NLANaturalIndexCode.run publishGroupArgs c).memory ((NLANaturalIndexCode.run publishGroupArgs c).indices 132790+2*i)-_‖≤_
    rw [addr,mem];exact results i hi
  · intro x hx;exact (congrFun mem x).trans (old x hx)
end NLARootBatch.Packed
end
