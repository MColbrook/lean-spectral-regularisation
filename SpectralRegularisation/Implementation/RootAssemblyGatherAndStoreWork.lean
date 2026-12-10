module


public import SpectralRegularisation.Implementation.RootAssemblySolveGatheredWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisProtectedShiftWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyBasisFile NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis
  NLAMatrixMemoryRefinement NLARootAssemblyRetainedCoordinates NLARootLiteralFirstSelection NLABalancedRecoveryStageSequence NLARootAssemblyFirstStop NLARootAssemblyShiftWrite

def gatherAndStore:=sequenceProgram gatherBoth solveGathered
def gatherStoreCost (n m:ℕ):=n*(28*n+44)+54+1+(6+NLAOrdinaryRectangularTransposeProgram.transposeClock n n+1+(n*(28*n+44)+13))+1+solveCost n m

theorem gather_and_store {n m:ℕ} (hm:m≤n) (hn:0<n) (A:CMatrix n) (sel par s:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ) (δ:ℝ) (mono:StrictMono e)
    (rng:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2)
    (data:MeasuredOutput hm A δ sel par e o z) (selection:BasisSelection n sel s) (origin:PhysicalOperands par s o)
    (pair:s.indices 150137=s.indices 150136+2*(n*n)) (room:2*n≤s.indices 150136)
    (values:∀ i:Fin n,NLAPolynomialDegree.readComplex s.memory (s.indices 150136-2*n) i.val=(assembledOutput hm A sel par e o z).eigenvalues i)
    (Y:readMatrix s.memory (s.indices 150136) n=readMatrix par.memory (par.indices 91064) n*matrix n sel 120002)
    (Z:readMatrix s.memory (s.indices 150137) n=matrix n sel 120003*readMatrix par.memory (par.indices 91063) n):
    let out:=assembledOutput hm A sel par e o z
    ∃ t f,execute gatherAndStore t {s with pc:=0}=some f ∧ Halted gatherAndStore f ∧ t≤gatherStoreCost n m ∧
      readMatrix f.memory (s.indices 150136) n=out.eigenbasis ∧ readMatrix f.memory (s.indices 150137) n=out.inverseEigenbasis ∧
      (∀ j,j<s.indices 150136 → f.memory j=s.memory j) ∧
      (∀ i,needed i ∨ i=150136 ∨ i=150137 → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i):=by
  intro out
  let base:=fileBase n (s.indices 150136)
  let q:=cut hm
  obtain ⟨t,g,ex,hg,ct,cfg,count,cols,rows,frame,idx,reg⟩:=gather_both sel s selection hn e mono rng pair
  have keep:=gather_operand_indices s g t ex
  have y:=keep 150136 (Or.inr (Or.inl rfl))
  have zg:=keep 150137 (Or.inr (Or.inr rfl))
  have big:s.indices 150137+2*(n*n)≤base:=by dsimp only [base,fileBase];rw [pair];omega
  have before:s.indices 150136≤slot base n 21:=by
    have low:base≤slot base n 21:=by simp [slot]
    omega
  have external:∀ j,j<s.indices 150136 → g.memory j=s.memory j:=fun j hj=>frame j (Or.inl (hj.trans_le before))
  have input:InputMetadata base par g o out.eigenvalues:=by
    refine ⟨transport_operands par s g o origin keep external,?_,?_,?_,?_⟩
    · rwa [zg]
    · rwa [zg,y]
    · rwa [y]
    · intro i
      rw [y,←values i]
      have hi:=i.isLt
      apply congrArg₂ Complex.mk <;> apply external <;> omega
  have col (i:Fin n) (j:Fin m):contents n base g 21 i (q (.inl j))=(readMatrix par.memory (par.indices 91064) n*matrix n sel 120002) i (e j):=by
    have h:j.val<n:=by have hj:=j.isLt;omega
    exact (cols j i h).trans (congrFun (congrFun Y i) (e j))
  have row (i:Fin n) (j:Fin m):contents n base g 23 i (q (.inl j))=(matrix n sel 120003*readMatrix par.memory (par.indices 91063) n) (e j) i:=by
    have h:j.val<n:=by have hj:=j.isLt;omega
    exact (rows j i h).trans (congrFun (congrFun Z (e j)) i)
  obtain ⟨u,f,ey,hf,cu,right,left,mem,id,re⟩:=solve_gathered hm hn A sel par g e o z δ data cfg input col row
  have full:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  refine ⟨_,_,full,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,?_⟩
  · dsimp [gatherStoreCost];omega
  · change readMatrix f.memory (s.indices 150136) n=_;rwa [y] at right
  · change readMatrix f.memory (s.indices 150137) n=_;rwa [zg] at left
  · intro j low;exact (mem _ (by rwa [y])).trans (external _ low)
  · intro i hi
    have h:60600≤ i ∧ (i<150144 ∨ 150149< i):=by rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> decide
    exact (id _ h.1 h.2).trans (keep i hi)
  · intro i hi;exact (re i hi).trans (reg i (by omega))

theorem gather_store_clock {n m:ℕ} (hm:m≤n):gatherStoreCost n m≤3200*(n+1)^3+1400:=by
  have last:=solve_clock hm
  dsimp [gatherStoreCost,NLAOrdinaryRectangularTransposeProgram.transposeClock]
  nlinarith [Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

end NLARootAssemblyGridOrigin
end
