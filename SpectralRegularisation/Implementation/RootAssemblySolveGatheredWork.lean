module


public import SpectralRegularisation.Implementation.RootAssemblySolveInitializedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyBasisFile NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis
  NLAMatrixMemoryRefinement NLARootAssemblyRetainedCoordinates NLARootLiteralFirstSelection NLABalancedRecoveryStageSequence

def solveGathered:=sequenceProgram initializeAll calculateAndStore
def solveCost (n m:ℕ):=initializeCost n m (n-m)+1+(700*(n+1)^3+390)

theorem solve_gathered {n m base:ℕ} (hm:m≤n) (hn:0<n) (A:CMatrix n) (sel par s:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ) (δ:ℝ)
    (data:MeasuredOutput hm A δ sel par e o z)
    (setup:Layout n base s) (origin:InputMetadata base par s o (assembledOutput hm A sel par e o z).eigenvalues)
    (gy:∀ x j,contents n base s 21 x (cut hm (.inl j))=(readMatrix par.memory (par.indices 91064) n*matrix n sel 120002) x (e j))
    (gz:∀ x j,contents n base s 23 x (cut hm (.inl j))=(matrix n sel 120003*readMatrix par.memory (par.indices 91063) n) (e j) x):
    let out:=assembledOutput hm A sel par e o z
    ∃ t f,execute solveGathered t {s with pc:=0}=some f ∧ Halted solveGathered f ∧ t≤solveCost n m ∧
      readMatrix f.memory (s.indices 150136) n=out.eigenbasis ∧ readMatrix f.memory (s.indices 150137) n=out.inverseEigenbasis ∧
      (∀ j,j<s.indices 150136 → f.memory j=s.memory j) ∧
      (∀ i,60600≤ i → i<150144 ∨ 150149< i → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i):=by
  intro out
  let q:=cut hm
  obtain ⟨t,g,ex,hg,ct,value,external,idx,reg⟩:=initialize_all s par o out.eigenvalues setup origin hn hm q (fun _=>rfl) (fun _=>rfl)
  have cfg:Layout n base g:=⟨(idx _ (by decide) (by decide)).trans setup.dimension,fun i=>(idx _
    (by dsimp [key];omega) (Or.inr (by dsimp [key];omega))).trans (setup.pointers i)⟩
  have gData:=metadata_after par s g origin idx external
  obtain ⟨u,f,ey,hf,cu,right,left,mem,id,re⟩:=solve_initialized hm hn A sel par g e o z δ (contents n base s) data cfg value gData.pair gData.afterBases gy gz
  have full:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  have y:=idx 150136 (by decide) (by decide)
  have zptr:=idx 150137 (by decide) (by decide)
  have span:s.indices 150136≤base:=by have a:=origin.pair;have b:=origin.afterBases;omega
  refine ⟨_,_,full,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,?_⟩
  · dsimp [solveCost];omega
  · change readMatrix f.memory (s.indices 150136) n=_
    rwa [y] at right
  · change readMatrix f.memory (s.indices 150137) n=_
    rwa [zptr] at left
  · intro j low
    exact (mem _ (by rwa [y])).trans (external _ (Or.inl (low.trans_le span)))
  · intro i hi preserved
    exact (id _ hi).trans (idx _ hi preserved)
  · intro i hi;exact (re _ hi).trans (reg _ hi)

theorem solve_clock {n m:ℕ} (hm:m≤n):solveCost n m≤3000*(n+1)^3+1200:=by
  have hd:n-m≤n:=Nat.sub_le _ _
  have mm:m*m≤n*n:=Nat.mul_le_mul hm hm
  have dd:(n-m)*(n-m)≤n*n:=Nat.mul_le_mul hd hd
  dsimp [solveCost,initializeCost,retainedCost,childCost,spectralCost,NLAOrdinaryRectangularTransposeProgram.transposeClock]
  nlinarith [Nat.zero_le n,Nat.zero_le m,Nat.zero_le (n-m),Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

end NLARootAssemblyGridOrigin
end
