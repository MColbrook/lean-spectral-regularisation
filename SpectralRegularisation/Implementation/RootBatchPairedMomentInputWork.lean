module

public import SpectralRegularisation.Implementation.RootBatchPairedMomentTablesWork
public import SpectralRegularisation.Implementation.RootBatchScoreNormalizationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentExecutionData

def normalizeRoute : List NLANaturalIndexCode.Assignment :=
  [.literal 140011 0,.add 16 15 140011,.add 15 114002 140011,.add 17 140017 140011]
def pairedMomentInputs : Program :=
  sequenceProgram pairedMomentProgram (NLANaturalIndexCode.program normalizeRoute)

/-- Place both evaluated norm words and the preserved pairing pointer in the
normalizer's three actual input slots. -/
theorem paired_moment_inputs (a : MachineState) (pc : a.pc=0) (n m : ℕ)
    (dim : a.indices 0=n) (features : a.indices 1=m)
    (rc : a.indices 15+2*(n*m)≤a.indices 31) (rg : a.indices 16+2*(n*(m*m))≤a.indices 31)
    (lc : a.indices 140015+2*(n*m)≤a.indices 31) (lg : a.indices 140016+2*(n*(m*m))≤a.indices 31) :
    ∃ (t : ℕ) (f : MachineState),execute pairedMomentInputs t a=some f ∧ Halted pairedMomentInputs f ∧
      t≤2000*(n+1)*(m+1)^2+11 ∧ f.indices 0=n ∧
      f.indices 15=a.indices 31 ∧ f.indices 16=a.indices 31+2*n+4*m+2 ∧
      f.indices 17=a.indices 140017 ∧ f.indices 113707=a.indices 113707 ∧
      f.indices 31=a.indices 31+4*n+8*m+4 ∧
      (∀ j : ℕ, j < n →
        f.memory (f.indices 15+2*j)=(rowForm m (a.indices 15) (a.indices 16) j a.memory).re ∧
        f.memory (f.indices 16+2*j)=(rowForm m (a.indices 140015) (a.indices 140016) j a.memory).re) ∧
      (∀ i : ℕ, (i < a.indices 31 ∨ f.indices 31 ≤ i) → f.memory i=a.memory i) ∧
      f.indices 107700=a.indices 107700 ∧ f.registers 106180=a.registers 106180 := by
  obtain ⟨t,b,ex,hx,ct,bn,_,right,left,front,vals,mem,_,allow,_,pair,node,rad⟩:=
    paired_moment_tables a pc n m dim features rc rg lc lg
  let c:=NLANaturalIndexCode.run normalizeRoute {b with pc:=0}
  obtain ⟨eu,hu,_⟩:=NLANaturalIndexCode.program_correct normalizeRoute {b with pc:=0} rfl
  have ports : c.indices 15=b.indices 114002 ∧ c.indices 16=b.indices 15 ∧ c.indices 17=b.indices 140017 ∧
      c.indices 113707=b.indices 113707 ∧ c.indices 31=b.indices 31 ∧ c.indices 0=b.indices 0 ∧
      c.indices 107700=b.indices 107700 := by
    simp [c,normalizeRoute,NLANaturalIndexCode.run,NLANaturalIndexCode.applyAssignment,
      NLANaturalIndexCode.destination,NLANaturalIndexCode.value]
  obtain ⟨r,l,p,q,fr,d,al⟩:=ports
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hx eu,halted_sequence _ _ c hu,?_,d.trans bn,r.trans right,
    l.trans left,p.trans pair,q.trans node,fr.trans front,?_,?_,al.trans allow,rad⟩
  · change t+1+4≤_;omega
  · intro j hj
    change b.memory (c.indices 15+2*j)=_ ∧ b.memory (c.indices 16+2*j)=_
    rw [r,l]
    exact ⟨congrArg Complex.re (vals j hj).1,congrArg Complex.re (vals j hj).2⟩
  · intro i hi
    apply mem
    change i < a.indices 31 ∨ c.indices 31 ≤ i at hi
    rwa [fr] at hi

end NLARootBatch
end
