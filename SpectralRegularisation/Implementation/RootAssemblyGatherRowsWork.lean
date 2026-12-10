module


public import SpectralRegularisation.Implementation.RootAssemblyOrderedBasisColumnsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixTransposeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLARootAssemblyRetainedCollection NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

theorem collect_at_dim {n m:ℕ} (p d:ℕ) (s:MachineState) (nd:s.indices 150082=n)
    (ph:150020≤p) (dh:150020≤d) (e:Fin m ↪ Fin n) (mono:StrictMono e)
    (rng:∀ k,(∃ i,e i=k) ↔ values n (s.indices 114011) s k≤(s.registers 114001)^2)
    (space:s.indices p+2*n+2*(n*n)≤s.indices d) (scores:s.indices 114011+2*n≤s.indices d):
    ∃ t f,execute (collectMatrix p d) t {s with pc:=0}=some f ∧ Halted (collectMatrix p d) f ∧
      t≤n*(28*n+44)+13 ∧ f.indices 150015=m ∧
      (∀ j:Fin m,∀ row:Fin n,∀ h:j.val<n,readMatrix f.memory (s.indices d) n row ⟨j.val,h⟩=readMatrix s.memory (s.indices p) n row (e j)) ∧
      (∀ k,k<s.indices d ∨ s.indices d+2*(n*n)≤k → f.memory k=s.memory k) ∧
      (∀ j,150020≤j → f.indices j=s.indices j) ∧ (∀ j,202≤j → f.registers j=s.registers j):=by
  subst n
  exact collect_retained p d s ph dh e mono rng space scores

/-- Transpose the original dual matrix and compact its columns. These
are exactly the selected rows of the original dual, with no conjugation. -/
def gatherDual (p a b:ℕ):=sequenceProgram (transposeAt p a) (collectMatrix a b)

theorem gather_dual {n m:ℕ} (p a b:ℕ) (s:MachineState) (nd:s.indices 150082=n)
    (ph:150020≤p) (ah:150020≤a) (bh:150020≤b) (pos:0<n)
    (e:Fin m ↪ Fin n) (mono:StrictMono e)
    (rng:∀ k,(∃ i,e i=k) ↔ values n (s.indices 114011) s k≤(s.registers 114001)^2)
    (firstRoom:s.indices p+2*(n*n)≤s.indices a) (secRoom:s.indices a+2*n+2*(n*n)≤s.indices b)
    (scoreRoom:s.indices 114011+2*n≤s.indices a):
    ∃ t f,execute (gatherDual p a b) t {s with pc:=0}=some f ∧ Halted (gatherDual p a b) f ∧
      t≤6+NLAOrdinaryRectangularTransposeProgram.transposeClock n n+1+(n*(28*n+44)+13) ∧
      f.indices 150015=m ∧
      (∀ j:Fin m,∀ i:Fin n,∀ h:j.val<n,readMatrix f.memory (s.indices b) n i ⟨j.val,h⟩=readMatrix s.memory (s.indices p) n (e j) i) ∧
      (∀ z,z<s.indices a ∨ s.indices b+2*(n*n)≤z → f.memory z=s.memory z) ∧
      (∀ j,150020≤j → f.indices j=s.indices j) ∧ (∀ j,202≤j → f.registers j=s.registers j):=by
  obtain ⟨t,g,ex,hg,cost,mat,fr,keep,reg⟩:=transpose_at p a s (by omega) (by omega) (by simpa only [nd] using pos) (by simpa only [nd] using firstRoom)
  rw [nd] at cost mat fr
  have gn:g.indices 150082=n:=(keep _ (by decide)).trans nd
  have ga:g.indices a=s.indices a:=keep _ (by omega)
  have gb:g.indices b=s.indices b:=keep _ (by omega)
  have gs:g.indices 114011=s.indices 114011:=keep _ (by decide)
  have gc:g.registers 114001=s.registers 114001:=reg _ (by decide)
  have score:values n (g.indices 114011) g=values n (s.indices 114011) s:=by
    funext j
    change g.memory (g.indices 114011+2*j.val)=_
    rw [gs]
    exact fr _ (Or.inl (by have lt:=j.isLt;omega))
  obtain ⟨u,f,ey,hf,cu,num,cols,frame,idx,re⟩:=collect_at_dim a b g gn ah bh e mono
    (by simpa only [score,gc] using rng) (by simpa only [ga,gb] using secRoom) (by rw [gs,gb];omega)
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  refine ⟨_,_,both,halted_sequence _ _ _ hf,by omega,num,?_,?_,?_,?_⟩
  · intro j i h
    change readMatrix f.memory (s.indices b) n i ⟨j.val,h⟩=readMatrix s.memory (s.indices p) n (e j) i
    simpa only [ga,gb,mat,Matrix.transpose_apply] using cols j i h
  · intro z hz
    rw [gb] at frame
    exact (frame _ (by rcases hz with h|h <;> omega)).trans (fr _ (by rcases hz with h|h <;> omega))
  · intro j hj;exact (idx _ hj).trans (keep _ (by omega))
  · intro j hj;exact (re _ hj).trans (reg _ (by omega))

end NLARootAssemblyBasisWrite
end
