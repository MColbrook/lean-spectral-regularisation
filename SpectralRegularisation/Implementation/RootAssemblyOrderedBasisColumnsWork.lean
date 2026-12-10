module


public import SpectralRegularisation.Implementation.RootAssemblyCollectBasisColumnsWork
public import SpectralRegularisation.Implementation.RootAssemblyPackedEigenLabelsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLARootAssemblySpectrumWrite NLAMatrixMemoryRefinement
open NLARootAssemblyRetainedCollection NLARootAssemblyRetainedLabels

/-- The order-preserving embedding exposed by the mathematical selector
and the actual list of column labels have identical lengths and values. -/
theorem ordered_label_array {n m:ℕ} (e:Fin m ↪ Fin n) (mono:StrictMono e)
    (score:Fin n→ℝ) (threshold:ℝ) (range:∀ k,(∃ i,e i=k) ↔ score k≤threshold) :
    ∃ h:(labels score threshold n).length=m,∀ i:Fin m,(labels score threshold n).get ⟨i.val,by omega⟩=e i:=by
  let L:=labels score threshold n
  let lab:=embed score threshold n
  obtain ⟨inc,keys⟩:=embedding_spec score threshold n
  have same (k:Fin n) : (∃ i,e i=k) ↔ ∃ j,lab j=k:=by
    exact (range k).trans ((and_iff_right k.isLt).symm.trans (keys k).symm)
  have ranges : Finset.univ.map e=Finset.univ.map lab:=by
    ext k
    simpa using same k
  have len : L.length=m:=by
    simpa only [Finset.card_map,Finset.card_univ,Fintype.card_fin] using (congrArg Finset.card ranges).symm
  have h : (labels score threshold n).length=m:=len
  refine ⟨h,?_⟩
  subst m
  have equal:=NLARootAssemblyGridOrigin.equal_labels e lab mono inc same
  intro i
  exact (DFunLike.congr_fun equal i).symm

/-- The physically gathered columns agree with the original retained
indices even when they are interleaved with the discarded indices. -/
theorem collect_retained (src dest:ℕ) (s:MachineState) (pHi:150020≤src) (qHi:150020≤dest)
    {m:ℕ} (e:Fin m ↪ Fin (s.indices 150082)) (mono:StrictMono e)
    (range:∀ k,(∃ i,e i=k) ↔ values (s.indices 150082) (s.indices 114011) s k≤(s.registers 114001)^2)
    (room:s.indices src+2*s.indices 150082+2*(s.indices 150082*s.indices 150082)≤s.indices dest)
    (scoreRoom:s.indices 114011+2*s.indices 150082≤s.indices dest):
    let n:=s.indices 150082
    let x:=s.indices src
    let a:=s.indices dest
    ∃ t f,execute (collectMatrix src dest) t {s with pc:=0}=some f ∧ Halted (collectMatrix src dest) f ∧
      t≤n*(28*n+44)+13 ∧ f.indices 150015=m ∧
      (∀ j:Fin m,∀ row:Fin n,∀ h:j.val<n,readMatrix f.memory a n row ⟨j.val,h⟩=readMatrix s.memory x n row (e j)) ∧
      (∀ k,k<a ∨ a+2*(n*n)≤k → f.memory k=s.memory k) ∧
      (∀ j,150020≤j → f.indices j=s.indices j) ∧ (∀ j,202≤j → f.registers j=s.registers j):=by
  intro n x a
  obtain ⟨h,aligned⟩:=ordered_label_array e mono _ _ range
  obtain ⟨t,f,ex,hf,time,count,cols,mem,idx,reg⟩:=collect_matrix src dest s pHi qHi room scoreRoom
  refine ⟨t,f,ex,hf,time,count.trans h,?_,mem,idx,reg⟩
  intro j row hrow
  have hcol:=cols ⟨j.val,by omega⟩ row hrow
  rwa [aligned j] at hcol

end NLARootAssemblyBasisWrite
end
