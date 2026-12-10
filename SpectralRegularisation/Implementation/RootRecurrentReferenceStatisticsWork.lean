module

public import SpectralRegularisation.Implementation.RootIndividualMaterializedMatchWork
public import SpectralRegularisation.Implementation.RootPhysicalReentrySpansWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionStatisticsMeaningWork

@[expose] public section

/-! Recompute the selector statistics from the installed right and inverse
basis. The real and imaginary words of each diagonal pairing are exact. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentSelector
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootIndividualReference
  NLARootReferenceContinuation NLALocalIterationCandidateStatisticsData NLAPolynomialDegree
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLABalancedRecoveryStageSequence
open scoped BigOperators

def setup := [Assignment.literal 120090 0,.add 15 120002 120090,.add 16 120003 120090]
def prepared (a : MachineState) := run setup {a with pc:=0}
def statsCode := sequenceProgram (program setup) NLALocalIterationCandidateStatisticsProgram.statisticsProgram

theorem setup_abi (a : MachineState) :
    (prepared a).indices 15=a.indices 120002 ∧ (prepared a).indices 16=a.indices 120003 ∧
    (prepared a).indices 0=a.indices 0 ∧ (prepared a).indices 31=a.indices 31 ∧
    (prepared a).memory=a.memory ∧ (prepared a).registers=a.registers := by
  simp [prepared,setup,run,applyAssignment,destination,value]

def columnNormSq (n : ℕ) (s : MachineState) (i : Fin n) :=
  ∑ j : Fin n,Complex.normSq (physicalX n s j i)
def rowNormSq (n : ℕ) (s : MachineState) (i : Fin n) :=
  ∑ j : Fin n,Complex.normSq (physicalW n s i j)

private theorem sum_transport {V : Type*} [AddCommMonoid V] {n k : ℕ} (eq : n=k) (f : ℕ → V) :
    (∑ a : Fin n,f a.val) = ∑ a : Fin k,f a.val := by cases eq; rfl

theorem recompute (a : MachineState) (n : ℕ) (dim : a.indices 0=n)
    (live : StoredSpans n a.indices) (inv : physicalW n a*physicalX n a=1) :
    ∃ (t : ℕ) (out : MachineState),
      execute statsCode t {a with pc:=0}=some out ∧ Halted statsCode out ∧ t≤4+1000*(n+1)^2 ∧
      Prefix (a.indices 31) a out ∧ out.indices 0=n ∧
      out.indices 31=finalEnd n (a.indices 31) ∧ out.indices 15=alphaBase n (a.indices 31) ∧
      out.indices 16=betaBase n (a.indices 31) ∧ out.indices 17=pairingBase n (a.indices 31) ∧
      (∀ i : Fin n,NLAPolynomialDegree.readComplex out.memory (out.indices 15) i.val=(columnNormSq n a i:ℂ) ∧
        NLAPolynomialDegree.readComplex out.memory (out.indices 16) i.val=(rowNormSq n a i:ℂ) ∧ NLAPolynomialDegree.readComplex out.memory (out.indices 17) i.val=1) ∧
      out.indices 120004=a.indices 120004 ∧ out.indices 114004=a.indices 114004 ∧
      out.registers 114000=a.registers 114000 ∧ out.registers 114001=a.registers 114001 := by
  let b:={prepared a with pc:=0}
  obtain ⟨px,pw,n0,fr,mem,regs⟩:=setup_abi a
  have bn : b.indices 0=n:=n0.trans dim
  have lx : b.indices 15+2*(b.indices 0*b.indices 0)≤b.indices 31 := by
    change (prepared a).indices 15+2*(b.indices 0*b.indices 0)≤(prepared a).indices 31
    rw [px,bn,fr];simpa only [Nat.mul_assoc] using live.right
  have lw : b.indices 16+2*(b.indices 0*b.indices 0)≤b.indices 31 := by
    change (prepared a).indices 16+2*(b.indices 0*b.indices 0)≤(prepared a).indices 31
    rw [pw,bn,fr];simpa only [Nat.mul_assoc] using live.inverse
  obtain ⟨t,c,ex,hh,_,ct,r⟩:=NLALocalIterationCandidateStatisticsExecution.statisticsProgram_correct b rfl lx lw
  have before:=program_correct setup {a with pc:=0} rfl
  have trace:=execute_sequence _ _ _ _ _ _ _ before.1 before.2.1 ex
  have halt:=halted_sequence (program setup) NLALocalIterationCandidateStatisticsProgram.statisticsProgram c hh
  have time:=ct.trans (NLALocalIterationCandidateStatisticsGeometry.clock_quadratic _)
  rw [bn] at time
  subst n
  let out:=relocateState (program setup).length c
  have pr : b.indices 31=a.indices 31:=fr
  have fd:=r.frontier;have alpha:=r.alpha_pointer;have beta:=r.beta_pointer;have pair:=r.pairing_pointer
  rw [bn,pr] at fd alpha beta pair
  have cp (i : ℕ) (safe : i=120004 ∨ i=114004) : c.indices i=a.indices i:=by
    rcases safe with rfl|rfl
    all_goals
      apply Eq.trans (r.indices _ (by decide) (Or.inr (by decide)) (Or.inr (by decide)))
      rfl
  refine ⟨_,out,trace,halt,?_,?_,r.dimension.trans bn,fd,alpha,beta,pair,?_,cp _ (Or.inl rfl),cp _ (Or.inr rfl),?_,?_⟩
  · change 3+1+t≤_;omega
  · intro j hj;exact (r.memory j (Or.inl (pr ▸ hj))).trans (congrFun mem j)
  · intro i
    let j : Fin (b.indices 0):=⟨i.val,by rw [bn];exact i.isLt⟩
    have vals:=r.values j
    have hX : NLALocalIterationCandidateStatistics.columnSquare b j=columnNormSq (a.indices 0) a i:=by
      unfold NLALocalIterationCandidateStatistics.columnSquare columnNormSq physicalX rawMatrix
      simp only [show b.indices 15=a.indices 120002 from px, show b.memory=a.memory from mem]
      simp only [bn,j,Nat.mul_comm]
      exact sum_transport bn (fun k => Complex.normSq (NLAPolynomialDegree.readComplex a.memory (a.indices 120002) (k*a.indices 0+i.val)))
    have hW : NLALocalIterationCandidateStatistics.rowSquare b j=rowNormSq (a.indices 0) a i:=by
      unfold NLALocalIterationCandidateStatistics.rowSquare rowNormSq physicalW rawMatrix
      simp only [show b.indices 16=a.indices 120003 from pw, show b.memory=a.memory from mem]
      simp only [bn,j,Nat.mul_comm]
      exact sum_transport bn (fun k => Complex.normSq (NLAPolynomialDegree.readComplex a.memory (a.indices 120003) (i.val*a.indices 0+k)))
    have hP : NLALocalIterationCandidateStatistics.pairing b j=1:=by
      have hj:=congrArg (fun M : CMatrix (a.indices 0)=>M i i) inv
      unfold NLALocalIterationCandidateStatistics.pairing
      simp only [show b.indices 15=a.indices 120002 from px,show b.indices 16=a.indices 120003 from pw,show b.memory=a.memory from mem]
      simp only [bn,j,Nat.mul_comm]
      refine (sum_transport bn (fun k => NLAPolynomialDegree.readComplex a.memory (a.indices 120003) (i.val*a.indices 0+k) * NLAPolynomialDegree.readComplex a.memory (a.indices 120002) (k*a.indices 0+i.val))).trans ?_
      simpa only [physicalW,physicalX,rawMatrix,Matrix.mul_apply,Matrix.one_apply_eq,Nat.mul_comm] using hj
    exact ⟨vals.1.trans (congrArg (fun x : ℝ=>(x:ℂ)) hX),vals.2.1.trans (congrArg (fun x : ℝ=>(x:ℂ)) hW),vals.2.2.1.trans hP⟩
  · exact (r.registers _ (by decide)).trans (congrFun regs _)
  · exact (r.registers _ (by decide)).trans (congrFun regs _)

end NLARootRecurrentSelector
end
