module

public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork
public import SpectralRegularisation.Implementation.RootDirectPenaltyPublishedExecutionWork

@[expose] public section

/-! The individual and terminal phase choices in the manuscript use the adjusted
direction in both the trial and the proxy. This code reads the fitted columns
and the entire current proxy, including at a noninitial reference. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentPenalty
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootIndividualReference
  NLARootLocalStagePotential NLABalancedRecoveryStageSequence

def bind : List Assignment := [.literal 124090 0,.add 118001 110014 124090,.add 118002 110015 124090]
def input (s : MachineState) := {run bind {s with pc:=0} with pc:=0}
def code := sequenceProgram (program bind) NLARootDirectPenaltyPublished.program
def adjusted (n : ℕ) (s : MachineState) := rowOuter
  (fun i : Fin n=>NLAPolynomialDegree.readComplex s.memory (s.indices 110014) i.val)
  (fun i : Fin n=>NLAPolynomialDegree.readComplex s.memory (s.indices 110015) i.val)

theorem bind_args (s : MachineState) :
    (input s).indices 118001=s.indices 110014 ∧ (input s).indices 118002=s.indices 110015 ∧
    (input s).indices 118000=s.indices 118000 ∧ (input s).indices 0=s.indices 0 ∧
    (input s).indices 31=s.indices 31 ∧ (input s).indices 91010=s.indices 91010 ∧
    (input s).memory=s.memory ∧ (input s).registers=s.registers := by
  simp [input,bind,run,applyAssignment,destination,value]

theorem exact_adjusted_coefficient (p : Parameters) (s : MachineState) (nd : s.indices 0=p.n)
    (level : s.indices 91010=p.L) (delta : s.registers 90000=p.delta) (radius : s.registers 106180=p.radius)
    (proxy : s.indices 118000+2*(p.n*p.n)≤s.indices 31) (u : s.indices 110014+2*p.n≤s.indices 31)
    (v : s.indices 110015+2*p.n≤s.indices 31) :
    ∃ (t : ℕ) (f : MachineState),execute code t {s with pc:=0}=some f ∧ Halted code f ∧
      t≤4+80*(p.n+1)^2 ∧ f.memory=s.memory ∧
      NLAExponentialWeightCoefficientProgram.coefficientInput f=coefficient p (physicalE p.n s) (adjusted p.n s) := by
  obtain ⟨col,row,err,dim,fr,level',mem,regs⟩:=bind_args s
  have n0:=dim.trans nd
  have positive : 0<(input s).registers 90000:=by rw [regs,delta];exact p.delta_positive
  obtain ⟨f,ex,hf,h⟩:=NLARootDirectPenaltyPublished.program_correct (input s) rfl positive
    (by rw [err,n0,fr];exact proxy) (by rw [col,n0,fr];exact u) (by rw [row,n0,fr];exact v)
  have init:=program_correct bind {s with pc:=0} rfl
  have full:=execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 ex
  have stop:=halted_sequence (program bind) _ f hf
  have bound:=NLARootDirectPenaltyPublished.program_clock ((input s).indices 0)
  rw [n0] at bound
  have val:=NLARootDirectPenaltyPublished.result_paper_coefficient h p n0 (level'.trans level)
    ((congrFun regs _).trans delta) ((congrFun regs _).trans radius)
  rw [mem,err,col,row,NLARootInstalledArrayViews.matrix_words] at val
  refine ⟨_,_,full,stop,?_,h.memory.trans mem,val⟩
  change 3+1+(_+4)≤_
  rw [n0];omega

end NLARootRecurrentPenalty
end
