module

public import SpectralRegularisation.Implementation.BatchedCoreArbitraryOrderIdentityWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedAllocatedInitializedWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreArbitraryCoreEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLABatchedCoreTwoProductData NLABatchedCoreArbitraryOrderData NLABatchedCoreArbitraryOrderSetup
open NLABatchedCoreArbitraryOrderIdentity NLABatchedCoreHalfSwapCoefficient NLAPolynomialCoefficientArrayView
open NLABatchedCoreStoppedCache NLABatchedCoreStoppedAllocationData
open NLABatchedCoreStoppedAllocatedInitialized
variable {q R : ℕ}

def coreEntry (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (program coreAssignments) (allocatedInitializedProgram K scheme)

theorem coreEntry_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (N depth : ℕ)
    (hN : N=2^depth) (hn : L.halfPrecision ≤ N) (ha : L.alpha ≤ N)
    (initial : ℕ → ℝ) (s : MachineState) (hp : s.pc=0)
    (hc : PaddedCached L N depth s)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer)
    (hPrefix : ∀ z,z<L.buffer → s.memory z=initial z)
    (hV : Rows s.memory (NLABatchedCoreArbitraryOrderData.leftBase L) L.alpha N
      (fun row=>Polynomial.X^(gap L N)*rowPolynomial initial L.left L.halfPrecision row))
    (hW : Rows s.memory (NLABatchedCoreArbitraryOrderData.rightBase L N) L.beta N
      (fun row=>rowPolynomial initial L.right L.halfPrecision row)) :
    ∃ ticks t,execute (coreEntry K scheme) ticks s=some t ∧ Halted (coreEntry K scheme) t ∧
      ticks ≤ NLABatchedCoreStoppedRoot.rootClock K q R (core L N) depth+
        L.beta*(8*(L.outputCount+gap L N)+41)+153 ∧
      RootCached (core L N) t ∧ PaddedCached L N depth t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount+gap L N,
        NLAPolynomialDegree.readComplex t.memory (core L N).output
          (col.val*(L.outputCount+gap L N)+k)=
            (Polynomial.X^(gap L N)*resultPolynomial L initial col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=initial z) ∧
      (∀ i,28000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run coreAssignments s
  obtain ⟨ea,haStop,_pa⟩:=program_correct coreAssignments s hp
  have hLen : coreAssignments.length=15 := by decide
  have hU' : (padded L N).weights+2*((padded L N).alpha*(padded L N).weightCount) ≤
      (padded L N).buffer := by dsimp only [padded,sourceEnd,NLABatchedCoreArbitraryOrderData.rightBase,NLABatchedCoreArbitraryOrderData.leftBase];omega
  have hV' : (padded L N).left+2*((padded L N).alpha*(padded L N).halfPrecision) ≤
      (padded L N).buffer := by dsimp only [padded,sourceEnd,NLABatchedCoreArbitraryOrderData.rightBase];omega
  have hW' : (padded L N).right+2*((padded L N).beta*(padded L N).halfPrecision) ≤
      (padded L N).buffer := le_rfl
  obtain ⟨tt,b,eb,hb,ct,cb,ub,mb,ib,rb⟩:=
    allocatedInitializedProgram_correct K scheme hK hq (padded L N) depth hN {a with pc:=0}
      rfl (NLABatchedCoreInputState.core_inputs_pc _ a (core_values L N depth s hc) 0) ha hU' hV' hW'
  change tt ≤ NLABatchedCoreStoppedRoot.rootClock K q R (core L N) depth+
    L.beta*(8*(L.outputCount+gap L N)+41)+137 at ct
  have hca : PaddedCached L N depth {a with pc:=0} := by
    apply padded_transfer L N depth s {a with pc:=0} hc
    intro i his
    change (run coreAssignments s).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have h : ∀ a∈coreAssignments,destination a<27400 := by simp [coreAssignments,destination]
    have hd:=h a ha
    omega
  have hcb : PaddedCached L N depth b := padded_transfer L N depth {a with pc:=0} b hca
    (fun i his=>ib i (by omega))
  have hSource:=padded_source L N initial s.memory hn hU hPrefix hV hW
  let t:=relocateState (program coreAssignments).length b
  have he:=execute_sequence (program coreAssignments) (allocatedInitializedProgram K scheme)
    s a b 15 tt (by simpa only [hLen] using ea) haStop eb
  have ht : Halted (coreEntry K scheme) t := halted_sequence _ _ b hb
  have cbT : RootCached (core L N) t :=
    NLABatchedCoreStoppedZeroSetup.cache_transfer (core L N) b t cb (fun _ _=>rfl)
  have hcbT : PaddedCached L N depth t := padded_transfer L N depth b t hcb (fun _ _=>rfl)
  refine ⟨15+1+tt,t,he,ht,by omega,cbT,hcbT,?_,?_,?_,?_⟩
  · intro col k hk
    have h:=ub col k hk
    simp only [a,run_memory] at h
    change NLAPolynomialDegree.readComplex b.memory (core L N).output
      (col.val*(L.outputCount+gap L N)+k)=
        (NLABatchedCoreLeafRepackAlgebra.sourcePackedLeaf (core L N) s.memory col).coeff k at h
    rw [hSource col] at h
    exact h
  · intro z hz
    have hB : L.buffer ≤ fresh (padded L N) := by
      dsimp only [fresh,padded,sourceEnd,NLABatchedCoreArbitraryOrderData.rightBase,NLABatchedCoreArbitraryOrderData.leftBase]
      omega
    exact (mb z (lt_of_lt_of_le hz hB)).trans
      ((congrFun (run_memory coreAssignments s) z).trans (hPrefix z hz))
  · intro i his
    apply Eq.trans (ib i (by omega))
    change (run coreAssignments s).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have h : ∀ a∈coreAssignments,destination a<28000 := by simp [coreAssignments,destination]
    have hd:=h a ha
    omega
  · intro i his
    exact (rb i his).trans (congrFun (run_reals coreAssignments s) i)

end NLABatchedCoreArbitraryCoreEntry
