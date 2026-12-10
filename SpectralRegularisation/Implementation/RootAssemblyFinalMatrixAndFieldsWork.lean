module


public import SpectralRegularisation.Implementation.RootAssemblyPublicAllWordsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisTrailingFrameWork
public import SpectralRegularisation.Implementation.RootAssemblySpectrumProductFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open NLARootAssemblyChildReceiver Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn
  NLARootAssemblyPublicError NLAMatrixMemoryRefinement NLARootAssemblyShiftWrite NLABalancedRecoveryStageSequence

def finishParentMatrix:=sequenceProgram (instructions 0 0 writeTrailing) (instructions 0 0 conjugate)

/-- Complete the actual triangular perturbation and its similarity while
retaining all three work arrays already written above the destination.
The four resulting packet fields have the mathematical parent values. -/
theorem finish_parent_fields {n m:ℕ} (hm:m≤n) (a:ℕ) (A:CMatrix n) (sel parent old solved:MachineState)
    (e:Fin m ↪ Fin n) (z:ℂ) (data:ParentData n m sel parent)
    (order:parent.indices 91063+2*(n*n)≤parent.indices 91064 ∧ parent.indices 91064+2*(n*n)≤parent.indices 91065)
    (access:Access n m parent (viewpoint a old)) (tr:NeededTransport a old solved)
    (phase:(⟨solved.registers (bank 0 8),solved.registers (bank 0 13)⟩:ℂ)=z):
    let d:=n-m
    let addr:=NLARootAssemblySpectrumWrite.base n d ((viewpoint a old).indices 150100)
    let o:=assembledOutput hm A sel parent e (response 0 a d old) z
    (∀ i:Fin n,readComplex (viewpoint a solved).memory addr i.val=o.eigenvalues i) →
    readMatrix (viewpoint a solved).memory (addr+2*n) n=o.eigenbasis →
    readMatrix (viewpoint a solved).memory (addr+2*n+2*(n*n)) n=o.inverseEigenbasis →
    ∃ (ta tb:ℕ) (f:MachineState),execute finishParentMatrix (3*ta+1+3*tb) {solved with pc:=0}=some f ∧ Halted finishParentMatrix f ∧
      ta≤18*d*d+15*d+35 ∧ tb≤100*(n+1)^3+24 ∧
      storedParent n a f-A=o.perturbation ∧ storedValues n a f=o.eigenvalues ∧
      storedBasisAt (2*n) n a f=o.eigenbasis ∧ storedBasisAt (2*n+2*(n*n)) n a f=o.inverseEigenbasis:=by
  intro d addr o values right left
  obtain ⟨ta,g,ex,hg,ca,ins,firstSafe,ptr,dim,block⟩:=write_products_needed_frame n m a hm parent old solved order access tr
  obtain ⟨tb,f,ey,hf,cb,loc,lastSafe,stored⟩:=store_inputs_frame hm A sel parent old solved g data block ins
  have full:=execute_sequence _ _ {solved with pc:=0} g f _ _ ex hg ey
  have atAddr:(viewpoint a f).indices 150122+2*(n*n)=addr:=by
    rw [loc,ptr,dim]
    change (viewpoint a old).indices 150100+words d+2*(n*n)+2*(n*n)=(viewpoint a old).indices 150100+words d+4*(n*n)
    omega
  have keep (j:ℕ) (hj:addr≤j):(viewpoint a f).memory j=(viewpoint a solved).memory j:=by
    have low:(viewpoint a old).indices 150100≤addr:=by dsimp only [addr,NLARootAssemblySpectrumWrite.base];omega
    exact (lastSafe j (by rwa [atAddr])).trans (firstSafe _ (low.trans hj))
  have read (p k:ℕ) (hp:addr≤p):readComplex (viewpoint a f).memory p k=readComplex (viewpoint a solved).memory p k:=
    congrArg₂ Complex.mk (keep _ (by omega)) (keep _ (by omega))
  have basis (off:ℕ) (B:CMatrix n) (known:readMatrix (viewpoint a solved).memory (addr+off) n=B):
      storedBasisAt off n a f=B:=by
    ext i j
    have entry:=congrFun (congrFun known i) j
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry] at entry
    change readComplex (viewpoint a f).memory ((viewpoint a f).indices 150122+2*(n*n)+off) (i.val*n+j.val)=_
    rw [atAddr,read (addr+off) _ (by omega)]
    exact entry
  have mat:=stored e
  rw [phase] at mat
  refine ⟨_,_,_,full,halted_sequence _ _ _ hf,ca,cb,mat,?_,basis _ _ right,?_⟩
  · funext i
    change readComplex (viewpoint a f).memory ((viewpoint a f).indices 150122+2*(n*n)) i.val=_
    rw [atAddr,read addr _ (le_refl _)]
    exact values i
  · apply basis
    simpa only [Nat.add_assoc] using left

end NLARootAssemblyGridOrigin
end
