module

public import SpectralRegularisation.Implementation.RootRepeatedPenaltyPencilPortsWork
public import SpectralRegularisation.Implementation.RootGuardPenaltyParametersWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentPenalty
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootLocalStagePotential

abbrev livePort (i : ℕ) := i∈[0,31,110012,110013,110014,110015,118000,120001,120002,120003,120004]

theorem guarded_output {p : Parameters} (preCode : Program) {a g : MachineState} {k : ℕ}
    (eg : execute preCode k {a with pc:=0}=some g) (hg : Halted preCode g)
    (level : a.indices 91010=p.L) (radius : a.registers 106180=p.radius) (delta : a.registers 90000=p.delta)
    (nd : g.indices 0=p.n) (ps : g.indices 118000+2*(p.n*p.n)≤g.indices 31)
    (us : g.indices 110014+2*p.n≤g.indices 31) (vs : g.indices 110015+2*p.n≤g.indices 31) :
    ∃ (j : ℕ) (f : MachineState),
      execute (sequenceProgram (NLARootPenaltyParameters.guarded preCode) code)
        (5+1+k+1+4+1+j) {a with pc:=0}=some f ∧ Halted (sequenceProgram (NLARootPenaltyParameters.guarded preCode) code) f ∧
      j≤4+80*(p.n+1)^2 ∧ f.memory=g.memory ∧
      (∀ i,livePort i → f.indices i=g.indices i) ∧ f.registers 106180=p.radius ∧
      NLAExponentialWeightCoefficientProgram.coefficientInput f=coefficient p (physicalE p.n g) (adjusted p.n g) := by
  obtain ⟨s,es,hs,mem,del,rad,lev,_,ix⟩:=NLARootPenaltyParameters.guarded_run preCode a g k eg hg
  have I (i : ℕ) (hi : livePort i) : s.indices i=g.indices i :=by
    simp only [livePort,List.mem_cons,List.not_mem_nil,or_false] at hi
    apply ix <;> omega
  have dim:=(I 0 (by decide)).trans nd
  have sp : s.indices 118000+2*(p.n*p.n)≤s.indices 31:=by simpa only [I 118000 (by decide),I 31 (by decide)] using ps
  have su : s.indices 110014+2*p.n≤s.indices 31:=by simpa only [I 110014 (by decide),I 31 (by decide)] using us
  have sv : s.indices 110015+2*p.n≤s.indices 31:=by simpa only [I 110015 (by decide),I 31 (by decide)] using vs
  obtain ⟨j,last,ej,hj,cj,_,val⟩:=exact_adjusted_coefficient p s dim (lev.trans level) (del.trans delta) (rad.trans radius) sp su sv
  obtain ⟨cm,ci,cr⟩:=pencil_ports dim (del.trans delta) sp su sv ej hj
  have pe : physicalE p.n s=physicalE p.n g:=by simp only [physicalE,mem,I 118000 (by decide)]
  have adj : adjusted p.n s=adjusted p.n g:=by simp only [adjusted,mem,I 110014 (by decide),I 110015 (by decide)]
  rw [pe,adj] at val
  refine ⟨j,_,execute_sequence _ _ _ _ _ _ _ es hs ej,halted_sequence _ _ _ hj,cj,cm.trans mem,?_,cr.trans (rad.trans radius),val⟩
  intro i hi
  have sub : pencilPort i:=by
    simp only [livePort,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact (ci i sub).trans (I i hi)
end NLARootRecurrentPenalty
end
