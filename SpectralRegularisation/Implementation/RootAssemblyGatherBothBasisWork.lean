module


public import SpectralRegularisation.Implementation.RootAssemblyGatherFirstBasisWork
public import SpectralRegularisation.Implementation.RootAssemblyGatherRowsWork
public import SpectralRegularisation.Implementation.RootAssemblyPublishCalculatedBasesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation NLARootAssemblyFirstStop NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement
open NLARootAssemblyBasisFile NLARootAssemblyRetainedCollection NLABalancedRecoveryStageSequence

def gatherBoth:=sequenceProgram gatherFirst (gatherDual 150137 (key 22) (key 23))

/-- The selected columns and selected transposed dual rows are gathered
from the same source cutoff and strictly increasing embedding. -/
theorem gather_both {n m:ℕ} (sel s:MachineState) (origin:BasisSelection n sel s) (hn:0<n)
    (e:Fin m ↪ Fin n) (mono:StrictMono e)
    (rng:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2)
    (next:s.indices 150137=s.indices 150136+2*(n*n)):
    let base:=fileBase n (s.indices 150136)
    let R:=fun i=>slot base n i
    ∃ t f,execute gatherBoth t {s with pc:=0}=some f ∧ Halted gatherBoth f ∧
      t≤n*(28*n+44)+54+1+(6+NLAOrdinaryRectangularTransposeProgram.transposeClock n n+1+(n*(28*n+44)+13)) ∧
      Layout n base f ∧ f.indices 150015=m ∧
      (∀ j:Fin m,∀ i:Fin n,∀ h:j.val<n,readMatrix f.memory (R 21) n i ⟨j.val,h⟩=readMatrix s.memory (s.indices 150136) n i (e j)) ∧
      (∀ j:Fin m,∀ i:Fin n,∀ h:j.val<n,readMatrix f.memory (R 23) n i ⟨j.val,h⟩=readMatrix s.memory (s.indices 150137) n (e j) i) ∧
      (∀ z,z<R 21 ∨ R 23+2*(n*n)≤z → f.memory z=s.memory z) ∧
      (∀ i,i<150190 → 150020≤ i → f.indices i=s.indices i) ∧ (∀ i,202≤ i → f.registers i=s.registers i):=by
  intro base R
  obtain ⟨t,g,ex,hg,ct,layout,count,cols,frame,idx,reg⟩:=gather_first sel s origin e mono rng
  change Layout n base g at layout
  have gp:g.indices 150137=s.indices 150137:=idx _ (by decide) (by decide)
  have gs:g.indices 114011=s.indices 114011:=
    execute_keeps_index gatherFirst 114011 _ {s with pc:=0} g (by unfold programKeepsIndex;decide) ex
  have gc:g.registers 114001=sel.registers 114001:=(reg _ (by decide)).trans origin.cutoff
  have small:s.indices 150137+2*(n*n)≤base:=by dsimp only [base,fileBase];rw [next];omega
  have minSlot (i:ℕ):base≤R i:=by dsimp only [R];simp [slot]
  have low:∀ z,z<R 21 ∨ R 21+2*(n*n)≤z → g.memory z=s.memory z:=frame
  have originalZ:=untouched_square n (s.indices 150137) (R 21) g s (Or.inl (small.trans (minSlot 21))) low
  have score:values n (g.indices 114011) g=(fun k:Fin n=>scoreWord sel k):=by
    funext j
    change g.memory (g.indices 114011+2*j.val)=_
    rw [gs]
    exact (low _ (Or.inl (by have lt:=j.isLt;have hh:=origin.room;have rr:=minSlot 21;omega))).trans (origin.scores j)
  have p22:g.indices (key 22)=R 22:=layout.pointers 22
  have p23:g.indices (key 23)=R 23:=layout.pointers 23
  have sep:=slot_room base n 22 23 (by decide)
  have earlier:=slot_room base n 21 22 (by decide)
  obtain ⟨u,f,ey,hf,cu,num,rows,fr,id,re⟩:=gather_dual 150137 (key 22) (key 23) g layout.dimension
    (by decide) (by decide) (by decide) hn e mono (by simpa only [score,gc] using rng)
    (by rw [gp,p22];exact small.trans (minSlot 22)) (by rw [p22,p23];exact sep)
    (by rw [gs,p22];have hs:=origin.room;have hbase:=minSlot 22;omega)
  have full:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  have fr2:∀ z,z<R 22 ∨ R 23+2*(n*n)≤z → f.memory z=g.memory z:=by simpa only [p22,p23] using fr
  have prefixMat:readMatrix f.memory (R 21) n=readMatrix g.memory (R 21) n:=by
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (R 22) _ _ (by change R 21+2*(n*n)≤R 22;change R 21+2*n+2*(n*n)≤R 22 at earlier;omega)
    intro z hz;exact fr2 _ (Or.inl hz)
  refine ⟨_,_,full,halted_sequence _ _ _ hf,by omega,⟨(id _ (by decide)).trans layout.dimension,?_⟩,num,?_,?_,?_,?_,?_⟩
  · intro j;exact (id _ (by dsimp [key];omega)).trans (layout.pointers j)
  · intro j i h
    change readMatrix f.memory (R 21) n i ⟨j.val,h⟩=_
    rw [prefixMat]
    exact cols j i h
  · intro j i h
    change readMatrix f.memory (R 23) n i ⟨j.val,h⟩=_
    simpa only [p23,gp,originalZ] using rows j i h
  · intro z hz
    change R 21+2*n+2*(n*n)≤R 22 at earlier
    change R 22+2*n+2*(n*n)≤R 23 at sep
    exact (fr2 _ (by rcases hz with h|h <;> omega)).trans (low _ (by rcases hz with h|h <;> omega))
  · intro i l h;exact (id _ h).trans (idx _ l h)
  · intro i h;exact (re _ h).trans (reg _ h)

end NLARootAssemblyGridOrigin
end
