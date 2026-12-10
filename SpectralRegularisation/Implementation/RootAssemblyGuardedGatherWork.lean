module


public import SpectralRegularisation.Implementation.RootAssemblyGatherAndStoreWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisProtectedShiftWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyBasisFile NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis
  NLAMatrixMemoryRefinement NLARootAssemblyRetainedCoordinates NLARootLiteralFirstSelection NLABalancedRecoveryStageSequence NLARootAssemblyFirstStop NLARootAssemblyShiftWrite

theorem protected_gather_and_store {n m:ℕ} (hm:m≤n) (hn:0<n) (A:CMatrix n) (sel par s:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ) (δ:ℝ) (mono:StrictMono e)
    (rng:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2)
    (data:MeasuredOutput hm A δ sel par e o z) (selection:BasisSelection n sel s) (origin:PhysicalOperands par s o)
    (pair:s.indices 150137=s.indices 150136+2*(n*n)) (room:2*n≤s.indices 150136)
    (values:∀ i:Fin n,NLAPolynomialDegree.readComplex s.memory (s.indices 150136-2*n) i.val=(assembledOutput hm A sel par e o z).eigenvalues i)
    (Y:readMatrix s.memory (s.indices 150136) n=readMatrix par.memory (par.indices 91064) n*matrix n sel 120002)
    (Z:readMatrix s.memory (s.indices 150137) n=matrix n sel 120003*readMatrix par.memory (par.indices 91063) n):
    let out:=assembledOutput hm A sel par e o z
    ∃ t f,execute (protectShift gatherAndStore) t {s with pc:=0}=some f ∧ Halted (protectShift gatherAndStore) f ∧ t≤gatherStoreCost n m+6 ∧
      readMatrix f.memory (s.indices 150136) n=out.eigenbasis ∧ readMatrix f.memory (s.indices 150137) n=out.inverseEigenbasis ∧
      (∀ j,j<s.indices 150136 → f.memory j=s.memory j) ∧
      (∀ i,needed i ∨ i=150136 ∨ i=150137 → f.indices i=s.indices i) ∧ f.registers 8=s.registers 8 ∧ f.registers 13=s.registers 13:=by
  intro out
  have original:PhysicalOperands par (NLARootAssemblyBasisWrite.saved s) o:=⟨origin.dimension,origin.childOrder,origin.parentRead,origin.parentRoom,origin.childRead,origin.childRoom⟩
  have select:BasisSelection n sel (NLARootAssemblyBasisWrite.saved s):=⟨selection.dimension,by simpa [NLARootAssemblyBasisWrite.saved] using selection.cutoff,selection.scores,selection.room⟩
  obtain ⟨t,f,ex,hf,ct,right,left,mem,idx,reg⟩:=gather_and_store hm hn A sel par (NLARootAssemblyBasisWrite.saved s) e o z δ mono rng data select original pair room values Y Z
  obtain ⟨g,eg,hg,gm,gi,re,im⟩:=protect_shift gatherAndStore s f t ex hf (reg 150300 (by decide)) (reg 150301 (by decide))
  refine ⟨_,_,eg,hg,by omega,?_,?_,?_,?_,re,im⟩
  · rw [gm];exact right
  · rw [gm];exact left
  · intro j low;rw [gm];exact mem _ low
  · intro i hi;rw [gi];exact idx _ hi

end NLARootAssemblyGridOrigin
end
