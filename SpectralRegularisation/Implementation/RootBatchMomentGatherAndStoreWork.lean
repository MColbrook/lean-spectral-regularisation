module

public import SpectralRegularisation.Implementation.RootBatchMomentGatheredDotFramesWork
public import SpectralRegularisation.Implementation.RootBatchMomentStoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open scoped BigOperators
def gatherAndStoreMoment := sequenceProgram gatheredMomentDot storeMoment
/-- The whole supported gather/dot/write is one fixed program. Its sole
overwrite in earlier RAM is the explicitly selected sparse table slot. -/
theorem gather_and_store_moment (a : MachineState) (pc : a.pc=0) (n : ℕ)
    (u v : ℕ→ℂ) (labels positions : ℕ→ℕ) (count : a.indices 185351=n)
    (labelSpan : ∀ i,i<n → a.indices 185350+i<a.indices 31)
    (mapSpan : ∀ i,i<n → a.indices 185355+labels i<a.indices 31)
    (featureSpan : ∀ i,i<n → mappedDotFeatureAt a i+2≤a.indices 31)
    (productSpan : ∀ i,i<n → a.indices 185356+2*positions i+2≤a.indices 31)
    (labelWords : ∀ i,i<n → a.memory (a.indices 185350+i)=(labels i:ℝ))
    (mapWords : ∀ i,i<n → a.memory (a.indices 185355+labels i)=(positions i:ℝ))
    (featureWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory (mappedDotFeatureAt a i) 0=u i)
    (productWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory (a.indices 185356+2*positions i) 0=v i) :
    ∃ t f,execute gatherAndStoreMoment t a=some f ∧ Halted gatherAndStoreMoment f ∧
      t≤(∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+61 ∧
      f.indices 31=a.indices 31+4*n+2 ∧ f.indices 0=a.indices 0 ∧
      NLAPolynomialDegree.readComplex f.memory (momentStoreAddress a) 0=
        (8:ℂ)*(∑ i∈Finset.range n,star (u i)*v i) ∧
      (∀ x,x<a.indices 31 → x≠momentStoreAddress a → x≠momentStoreAddress a+1 → f.memory x=a.memory x) ∧
      (∀ k,186000≤k → f.indices k=a.indices k ∧ f.registers k=a.registers k) ∧
      (∀ k,100000≤k → k<185210 → f.indices k=a.indices k) ∧
      (∀ k,100000≤k → k<185220 → f.registers k=a.registers k) := by
  obtain ⟨t,b,run,hb,time,_,front,original,value,old⟩ := gathered_moment_dot a pc n u v labels positions
    count labelSpan mapSpan featureSpan productSpan labelWords mapWords featureWords productWords
  obtain ⟨lowIndex,lowReal,high⟩ := gathered_moment_frames run
  let c := {b with pc:=0}
  obtain ⟨g,write,hg,data,mem,ix,re⟩ := store_moment c rfl
  let f := relocateState gatheredMomentDot.length g
  have address : momentStoreAddress c=momentStoreAddress a := by
    simp only [momentStoreAddress,c,(high 191100 (by decide)).1,(high 191101 (by decide)).1,
      (high 191102 (by decide)).1,(high 191103 (by decide)).1]
  refine ⟨t+1+15,f,execute_sequence _ _ _ _ _ _ _ run hb write,halted_sequence _ _ _ hg,
    by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (ix 31 (Or.inl (by decide))).trans front
  · exact (ix 0 (Or.inl (by decide))).trans original
  · exact (address ▸ data).trans value
  · intro x hx h0 h1
    exact (mem x (address ▸ h0) (by simpa only [address] using h1)).trans (old x hx)
  · intro k hk
    exact ⟨(ix k (Or.inr (by omega))).trans (high k hk).1,
      (re k (Or.inr (by omega))).trans (high k hk).2⟩
  · intro k lo hi;exact (ix k (Or.inl hi)).trans (lowIndex k lo (by omega))
  · intro k lo hi;exact (re k (Or.inl hi)).trans (lowReal k lo (by omega))
#print axioms gather_and_store_moment
end NLARootBatch.MomentConstruction
end
