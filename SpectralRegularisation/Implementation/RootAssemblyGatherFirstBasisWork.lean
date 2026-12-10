module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralBasisSelectionWork
public import SpectralRegularisation.Implementation.RootAssemblyOrderedBasisColumnsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement
open NLARootAssemblyFirstStop
open NLARootAssemblyBasisFile NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootAssemblyRetainedCollection

/-- Allocate the ordinary matrix workspace, then compact exactly the
columns of the first physical basis product selected by the original cutoff. -/
def gatherFirst:=sequenceProgram (program fileArgs) (collectMatrix 150136 (key 21))

theorem gather_first {n m:ℕ} (sel s:MachineState) (origin:BasisSelection n sel s)
    (e:Fin m ↪ Fin n) (mono:StrictMono e)
    (range:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2):
    let y:=s.indices 150136
    let base:=fileBase n y
    let dest:=slot base n 21
    ∃ t f,execute gatherFirst t {s with pc:=0}=some f ∧ Halted gatherFirst f ∧
      t≤n*(28*n+44)+54 ∧ Layout n base f ∧ f.indices 150015=m ∧
      (∀ j:Fin m,∀ row:Fin n,∀ h:j.val<n,readMatrix f.memory dest n row ⟨j.val,h⟩=readMatrix s.memory y n row (e j)) ∧
      (∀ z,z<dest ∨ dest+2*(n*n)≤z → f.memory z=s.memory z) ∧
      (∀ i,i<150190 → 150020≤ i → f.indices i=s.indices i) ∧
      (∀ i,202≤ i → f.registers i=s.registers i):=by
  intro y base dest
  let g:=run fileArgs {s with pc:=0}
  obtain ⟨eg,hg,layout,mem,re,idx⟩:=allocate_file s
  change Layout (s.indices 150082) (fileBase (s.indices 150082) y) g at layout
  rw [origin.dimension] at layout
  change Layout n base g at layout
  have gn:g.indices 150082=n:=layout.dimension
  have gy:g.indices 150136=y:=idx _ (Or.inl (by decide))
  have gs:g.indices 114011=s.indices 114011:=idx _ (Or.inl (by decide))
  have gp:g.indices (key 21)=dest:=layout.pointers 21
  have loose:y+2*n+2*(n*n)≤dest:=by
    dsimp [dest,base,fileBase,slot,pitch]
    omega
  have sourceRoom:g.indices 150136+2*g.indices 150082+2*(g.indices 150082*g.indices 150082)≤g.indices (key 21):=by rw [gy,gn,gp];exact loose
  have scoreRoom:g.indices 114011+2*g.indices 150082≤g.indices (key 21):=by
    rw [gs,gn,gp];exact origin.room.trans (by omega)
  have cut:g.registers 114001=sel.registers 114001:=(congrFun re _).trans origin.cutoff
  have gm:g.memory=s.memory:=mem
  have valuesEq:values n (g.indices 114011) g=(fun k:Fin n=>scoreWord sel k):=by
    funext k
    change g.memory (g.indices 114011+2*k.val)=_
    rw [gs,gm]
    exact origin.scores k
  have prepare {k:ℕ} (hn:g.indices 150082=k) (e':Fin m ↪ Fin k) (mono':StrictMono e')
      (rng:∀ j,(∃ i,e' i=j) ↔ values k (g.indices 114011) g j≤(g.registers 114001)^2):
      ∃ t f,execute (collectMatrix 150136 (key 21)) t {g with pc:=0}=some f ∧ Halted (collectMatrix 150136 (key 21)) f ∧
        t≤k*(28*k+44)+13 ∧ f.indices 150015=m ∧
        (∀ j:Fin m,∀ row:Fin k,∀ h:j.val<k,readMatrix f.memory dest k row ⟨j.val,h⟩=readMatrix g.memory y k row (e' j)) ∧
        (∀ z,z<dest ∨ dest+2*(k*k)≤z → f.memory z=g.memory z) ∧
        (∀ j,150020≤j → f.indices j=g.indices j) ∧ (∀ j,202≤j → f.registers j=g.registers j):=by
    subst k
    simpa only [gy,gp] using collect_retained 150136 (key 21) g (by decide) (by decide) e' mono' rng sourceRoom scoreRoom
  obtain ⟨t,f,ex,hf,cost,count,cols,fr,keep,reg⟩:=prepare gn e mono (by simpa only [valuesEq,cut] using range)
  have full:=execute_sequence (program fileArgs) (collectMatrix 150136 (key 21)) {s with pc:=0} g f _ _ eg hg ex
  have done:=halted_sequence (program fileArgs) (collectMatrix 150136 (key 21)) f hf
  refine ⟨_,_,full,done,by omega,⟨(keep _ (by decide)).trans gn,?_⟩,count,?_,?_,?_,?_⟩
  · intro i
    exact (keep _ (by dsimp [key];omega)).trans (layout.pointers i)
  · intro j row h
    change readMatrix f.memory dest n row ⟨j.val,h⟩=readMatrix s.memory y n row (e j)
    simpa only [gm] using cols j row h
  · intro z hz;exact (fr z hz).trans (congrFun mem z)
  · intro i low high;exact (keep i high).trans (idx i (Or.inl low))
  · intro i hi;exact (reg i hi).trans (congrFun re i)

end NLARootAssemblyGridOrigin
end
