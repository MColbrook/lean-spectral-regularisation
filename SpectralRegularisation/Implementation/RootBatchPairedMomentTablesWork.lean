module

public import SpectralRegularisation.Implementation.RootBatchAddressedMomentPassWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAPolynomialDegree NLALocalIterationMixedMomentExecutionData
  NLALocalIterationMixedMomentProgram NLALocalIterationMixedMomentGeometry NLABalancedRecoveryStageSequence

def momentRoute : List NLANaturalIndexCode.Assignment :=
  [.literal 140011 0,.add 114002 15 140011,.add 15 140015 140011,.add 16 140016 140011]
def pairedMomentProgram : Program :=
  sequenceProgram (sequenceProgram evaluatorProgram (NLANaturalIndexCode.program momentRoute)) evaluatorProgram

/-- Two executions of the audited evaluator, preserving the first result and
reading both Gram tables from the original RAM state. -/
theorem paired_moment_tables (a : MachineState) (pc : a.pc=0) (n m : ℕ)
    (dim : a.indices 0=n) (features : a.indices 1=m)
    (rc : a.indices 15+2*(n*m)≤a.indices 31) (rg : a.indices 16+2*(n*(m*m))≤a.indices 31)
    (lc : a.indices 140015+2*(n*m)≤a.indices 31) (lg : a.indices 140016+2*(n*(m*m))≤a.indices 31) :
    ∃ (t : ℕ) (f : MachineState),execute pairedMomentProgram t a=some f ∧ Halted pairedMomentProgram f ∧
      t≤2000*(n+1)*(m+1)^2+6 ∧ f.indices 0=n ∧ f.indices 1=m ∧
      f.indices 114002=a.indices 31 ∧ f.indices 15=a.indices 31+2*n+4*m+2 ∧
      f.indices 31=a.indices 31+4*n+8*m+4 ∧
      (∀ j : ℕ,j < n →
        readComplex f.memory (f.indices 114002) j=((rowForm m (a.indices 15) (a.indices 16) j a.memory).re:ℂ) ∧
        readComplex f.memory (f.indices 15) j=((rowForm m (a.indices 140015) (a.indices 140016) j a.memory).re:ℂ)) ∧
      (∀ i : ℕ,(i < a.indices 31 ∨ f.indices 31 ≤ i) → f.memory i=a.memory i) ∧
      f.indices 114001=a.indices 114001 ∧ f.indices 107700=a.indices 107700 ∧
      f.registers 114001=a.registers 114001 ∧ f.indices 140017=a.indices 140017 ∧
      f.indices 113707=a.indices 113707 ∧ f.registers 106180=a.registers 106180 := by
  obtain ⟨t,b,ex,hx,ct,bn,bm,br,bf,rv,bmem,bix,breg⟩:=
    addressed_moment_pass n m _ _ _ a pc dim features rfl rfl rfl rc rg
  let c:=NLANaturalIndexCode.run momentRoute {b with pc:=0}
  obtain ⟨route,hr,_⟩:=NLANaturalIndexCode.program_correct momentRoute {b with pc:=0} rfl
  have mid:=execute_sequence _ _ _ _ _ _ _ ex hx route
  have hmid:=halted_sequence evaluatorProgram (NLANaturalIndexCode.program momentRoute) c hr
  let d:={c with pc:=0}
  have words : d.indices 114002=b.indices 15 ∧ d.indices 15=b.indices 140015 ∧ d.indices 16=b.indices 140016 ∧
      d.indices 31=b.indices 31 ∧ d.indices 0=b.indices 0 ∧ d.indices 1=b.indices 1 ∧
      d.indices 114001=b.indices 114001 ∧ d.indices 107700=b.indices 107700 := by
    simp [d,c,momentRoute,NLANaturalIndexCode.run,NLANaturalIndexCode.applyAssignment,
      NLANaturalIndexCode.destination,NLANaturalIndexCode.value,Function.update_apply]
  obtain ⟨ptr,lc',lg',fr,dn,dm,node,allow⟩:=words
  have cptr:=lc'.trans (bix 140015 (by decide) (by decide))
  have gptr:=lg'.trans (bix 140016 (by decide) (by decide))
  have old : a.indices 31≤b.indices 31:=by omega
  obtain ⟨u,last,eu,hu,cu,ln,lm,lr,lf,vs,fmem,fix,freg⟩:=addressed_moment_pass n m
    (a.indices 140015) (a.indices 140016) (b.indices 31) d rfl (dn.trans bn) (dm.trans bm)
    cptr gptr fr (lc.trans old) (lg.trans old)
  have f31 : last.indices 31=a.indices 31+4*n+8*m+4:=by omega
  have kept:= (fix 114002 (by decide) (by decide)).trans (ptr.trans br)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ mid hmid eu,halted_sequence _ _ _ hu,?_,ln,lm,kept,lr.trans bf,f31,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change t+1+4+1+u≤_
    nlinarith only [ct,cu]
  · intro j hj
    change readComplex last.memory (last.indices 114002) j=_ ∧ readComplex last.memory (last.indices 15) j=_
    rw [kept,lr]
    constructor
    · have eq:=complex_prefix b.memory last.memory (b.indices 31) (a.indices 31) j
        (fun i hi=>fmem i (Or.inl hi)) (by omega)
      exact eq.trans (rv j hj)
    · have eq:=rowForm_prefix n m (a.indices 140015) (a.indices 140016) (a.indices 31) j a.memory b.memory
        hj lc lg (fun i hi=>bmem i (Or.inl hi))
      exact (vs j hj).trans (congrArg (fun z : ℂ => (z.re:ℂ)) eq)
  · intro i hi
    change last.memory i=a.memory i
    change (i < a.indices 31 ∨ last.indices 31 ≤ i) at hi
    exact (fmem i (by omega)).trans (bmem i (by omega))
  · exact (fix 114001 (by decide) (by decide)).trans (node.trans (bix _ (by decide) (by decide)))
  · exact (fix 107700 (by decide) (by decide)).trans (allow.trans (bix _ (by decide) (by decide)))
  · exact (freg 114001 (by decide)).trans (breg _ (by decide))
  · have eq : d.indices 140017=b.indices 140017 := by
      simp [d,c,momentRoute,NLANaturalIndexCode.run,NLANaturalIndexCode.applyAssignment,
        NLANaturalIndexCode.destination,Function.update_apply]
    exact (fix 140017 (by decide) (by decide)).trans (eq.trans (bix _ (by decide) (by decide)))
  · have eq : d.indices 113707=b.indices 113707 := by
      simp [d,c,momentRoute,NLANaturalIndexCode.run,NLANaturalIndexCode.applyAssignment,
        NLANaturalIndexCode.destination,Function.update_apply]
    exact (fix 113707 (by decide) (by decide)).trans (eq.trans (bix _ (by decide) (by decide)))
  · exact (freg 106180 (by decide)).trans (breg _ (by decide))

end NLARootBatch
end
