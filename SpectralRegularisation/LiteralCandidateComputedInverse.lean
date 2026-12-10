module

public import SpectralRegularisation.LiteralCandidateDiagonalisation
public import SpectralRegularisation.Implementation.ExternalUniformInverseBackendWork
public import SpectralRegularisation.Implementation.RootSeedTriangularViewsWork

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace NLALiteralCandidateComputedInverse

open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootLiteralInitialNormalizedAdoption
open scoped Matrix.Norms.L2Operator

/-- Copy the actual basis, order, and fresh frontier to the ordinary inverse ABI. -/
def arguments : List Assignment :=
  [.literal 1303 0,.add 1300 0 1303,.add 1301 91088 1303,.add 1302 31 1303]

def prepared (s : MachineState) : MachineState := run arguments {s with pc:=0}

theorem argument_values (s : MachineState) :
    (prepared s).indices 1300=s.indices 0 ∧ (prepared s).indices 1301=s.indices 91088 ∧
    (prepared s).indices 1302=s.indices 31 ∧ (prepared s).indices 115022=s.indices 115022 := by
  simp [prepared,arguments,run,applyAssignment,destination,value,Function.update]

def stages (candidate inv : Program) : List Program :=
  [candidate,NLANaturalIndexCode.program arguments,inv]

def outputProgram (candidate inv : Program) : Program :=
  let kernels:=stages candidate inv
  chainCode kernels 0 ((kernels.map List.length).sum)++[.halt]

theorem output_halted (candidate inv : Program) (s : MachineState)
    (hp : s.pc=((stages candidate inv).map List.length).sum) :
    Halted (outputProgram candidate inv) s := by
  have h:=instruction_at_prefix
    (chainCode (stages candidate inv) 0 ((stages candidate inv).map List.length).sum) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,outputProgram,hp] using h

/-- The fixed machine physically computes its basis, distinct eigenvalues and
two-sided inverse from every admissible original input. It returns pointers
1301, 115022 and 1302 respectively. The perturbation remains a mathematical
witness in this endpoint. -/
theorem exists_computed_inverse_diagonalisation :
    ∃ code : Program, ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
      2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
      ∃ ticks final, execute code ticks (initialState n A delta)=some final ∧ Halted code final ∧
        let X:=readMatrix final.memory (final.indices 1301) n
        let W:=readMatrix final.memory (final.indices 1302) n
        let z:=queries n final
        ∃ E : CMatrix n, ‖E‖ < delta/2 ∧ Function.Injective z ∧
          X*W=1 ∧ W*X=1 ∧ A+E=X*Matrix.diagonal z*W ∧ 0<spectralGap (A+E) := by
  obtain ⟨b⟩:=NLAExternalUniformInverseBackend.exists_uniform_inverse_backend_below_238
  obtain ⟨_,candidate,_,_,allInputs⟩:=
    exists_verified_literal_initial_normalized_adoption_candidates b.scheme b.radix_ge_two
  refine ⟨outputProgram candidate b.program,?_⟩
  intro n A delta hn hd hHalf hA
  obtain ⟨a,u,c,t,reference,roots,raw,normalized,D,p,C,_,_,data,first,firstHalt,_,result,same⟩:=
    allInputs n A delta hn hd hHalf hA
  obtain ⟨V,E,small,inj,hXV,hVX,diag,gap,_,_⟩ :=
    literal_candidate_diagonalisation data result same
  let X:=readMatrix normalized.memory (normalized.indices 91088) n
  have unit : IsUnit X := ⟨⟨X,V,hXV,hVX⟩,rfl⟩
  let entry : MachineState:={prepared normalized with pc:=0}
  have m : entry.memory=normalized.memory := run_memory arguments {normalized with pc:=0}
  obtain ⟨dim,src,dst,zp⟩:=argument_values normalized
  have entryN : entry.indices 1300=n := dim.trans result.dimension
  have entryUnit : IsUnit (readMatrix entry.memory (normalized.indices 91088) n) := by
    rw [m];exact unit
  obtain ⟨rt,done,invRun,invHalt,_,_,leftInv,rightInv,mem,indices,_⟩:=
    b.standalone n (normalized.indices 91088) (normalized.indices 31) entry rfl entryN src dst entryUnit
  let cutoff:=normalized.indices 31
  have fresh : cutoff ≤ NLAUniformGramInverseRootSetup.freshBase n (normalized.indices 91088) cutoff := by
    unfold NLAUniformGramInverseRootSetup.freshBase
    exact (Nat.le_add_right cutoff _).trans (Nat.le_max_right _ _)
  have low : ∀ i,i < cutoff → done.memory i=normalized.memory i := by
    intro i hi
    rw [←m]
    exact mem i (Or.inl hi) (Or.inl (lt_of_lt_of_le hi fresh))
  have basisLive : normalized.indices 91088+2*(n*n) ≤ cutoff := by
    rw [show cutoff=normalized.indices 91091 from result.frontier,result.right_pointer,result.end_pointer]
    omega
  have queryLive : normalized.indices 115022+2*n ≤ cutoff := by
    have ptr:=result.indices 115022 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
      (by decide) (by decide) (by decide) (by decide)
    rw [ptr,show cutoff=normalized.indices 91091 from result.frontier,result.end_pointer]
    have h:=data.query_live
    omega
  have doneBasis : readMatrix done.memory (done.indices 1301) n=X := by
    rw [(indices 1301 (by decide)).trans src]
    exact NLARootSeedTriangularViews.readMatrix_prefix_eq n _ cutoff _ _ basisLive low
  have doneQuery : queries n done=queries n normalized := by
    funext i
    unfold queries
    rw [(indices 115022 (by decide)).trans zp]
    exact NLARootLiteralInitialAdoptionCandidates.query_words_prefix _ _ _ cutoff queryLive low i
  let W:=readMatrix done.memory (done.indices 1302) n
  have Wptr : done.indices 1302=normalized.indices 31 := (indices 1302 (by decide)).trans dst
  rw [m] at leftInv rightInv
  have hWX : W*X=1 := by simpa only [W,Wptr,X] using leftInv
  have hXW : X*W=1 := by simpa only [W,Wptr,X] using rightInv
  have eqW : V=W := by
    calc V=V*(X*W) := by rw [hXW,mul_one]
         _=(V*X)*W := (mul_assoc _ _ _).symm
         _=W := by change V*X=1 at hVX;rw [hVX,one_mul]
  let firstTicks:=(((a+1+(u+1+0))+1+(c+1+0))+1+(t+1+0))
  let ticks:=firstTicks+1+(arguments.length+1+(rt+1+0))
  have setup:=NLANaturalIndexCode.program_correct arguments {normalized with pc:=0} rfl
  have trace : ChainExecution (stages candidate b.program) (initialState n A delta) ticks done :=
    .cons _ _ _ normalized done firstTicks _ first firstHalt
      (.cons _ _ normalized (prepared normalized) done arguments.length _ setup.1 setup.2.1
        (.cons _ [] (prepared normalized) done done rt 0 invRun invHalt (.nil done)))
  let target:=((stages candidate b.program).map List.length).sum
  have he:=NLARootChargedChainEndpoint.chain_executes (stages candidate b.program) target
    (by simp [stages]) (initialState n A delta) done ticks rfl trace
  refine ⟨ticks,{done with pc:=target},he,output_halted candidate b.program _ rfl,?_⟩
  change ∃ E : CMatrix n, ‖E‖<delta/2 ∧ Function.Injective (queries n done) ∧
    readMatrix done.memory (done.indices 1301) n*W=1 ∧ W*readMatrix done.memory (done.indices 1301) n=1 ∧
    A+E=readMatrix done.memory (done.indices 1301) n*Matrix.diagonal (queries n done)*W ∧
    0<spectralGap (A+E)
  rw [doneBasis,doneQuery]
  exact ⟨E,small,inj,hXW,hWX,eqW ▸ diag,gap⟩

end NLALiteralCandidateComputedInverse
end
