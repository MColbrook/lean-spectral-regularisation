module


public import SpectralRegularisation.Implementation.RootAssemblyParentBasisShiftWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootAssemblyGridOrigin NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn NLARootAssemblyRetainedCollection NLAMatrixMemoryRefinement NLARootLocalStagePotential

structure Sources (n:ℕ) (sel parent s:MachineState):Prop where
  dimension:s.indices 150082=n
  room:∀ i:ℕ,i=91063 ∨ i=91064 ∨ i=120002 ∨ i=120003 →
      s.indices i+2*(n*n)≤basisBase n (s.indices 114013) (s.indices 150100)
  basis:∀ i:ℕ,i=120002 ∨ i=120003 → readMatrix s.memory (s.indices i) n=matrix n sel i
  similarity:∀ i:ℕ,i=91063 ∨ i=91064 → readMatrix s.memory (s.indices i) n=readMatrix parent.memory (parent.indices i) n

theorem basis_sources {n m:ℕ} (a:ℕ) (sel par f written:MachineState)
    {A:CMatrix n} {δ:ℝ} {seed:Program} {p:Parameters} (res:NLARootLiteralFirstSelection.Result n A δ seed p sel)
    (access:Access n m par (viewpoint a f)) (carry:BasisCarried n sel (viewpoint a f)) (tr:Transport a f written)
    (cursor:(viewpoint a f).indices 31=(viewpoint a f).indices 150100+words (n-m)):
    Sources n sel par (viewpoint a written):=by
  let v:=viewpoint a f
  let s:=viewpoint a written
  let dest:=basisBase n (s.indices 114013) (s.indices 150100)
  have nn:s.indices 150082=n:=(tr.indices _ (by decide) (by decide)).trans access.dimension
  have dd:s.indices 114013=n-m:=(tr.indices _ (by decide) (by decide)).trans access.childOrder
  have pp:s.indices 150100=v.indices 150100:=tr.indices _ (by decide) (by decide)
  change v.indices 31=v.indices 150100+words (n-m) at cursor
  have fit:v.indices 31≤dest:=by
    dsimp only [dest,basisBase,NLARootAssemblySpectrumWrite.base];rw [dd,pp,cursor];omega
  have sPtr (i:ℕ) (hi:i=91063 ∨ i=91064):s.indices i=par.indices i:=by
    rcases hi with rfl|rfl
    · exact (tr.indices _ (by decide) (by decide)).trans (access.matrices _ (Or.inl rfl))
    · exact (tr.indices _ (by decide) (by decide)).trans (access.matrices _ (Or.inr (Or.inl rfl)))
  have bPtr (i:ℕ) (hi:i=120002 ∨ i=120003):s.indices i=sel.indices i:=by
    rcases hi with rfl|rfl
    · exact (tr.indices _ (by decide) (by decide)).trans carry.xptr
    · exact (tr.indices _ (by decide) (by decide)).trans carry.wptr
  have sFits (i:ℕ) (hi:i=91063 ∨ i=91064):par.indices i+2*(n*n)≤par.indices 31:=by
    rcases hi with rfl|rfl
    · exact access.spans _ (Or.inl rfl)
    · exact access.spans _ (Or.inr (Or.inl rfl))
  have bFits (i:ℕ) (hi:i=120002 ∨ i=120003):sel.indices i+2*(n*n)≤sel.indices 31:=by
    rcases hi with rfl|rfl <;> first | exact res.reference.x_span | exact res.reference.w_span
  have original:sel.indices 31≤protectedEnd n sel:=by unfold protectedEnd destBase;omega
  refine ⟨nn,?_,?_,?_⟩
  · intro i hi
    change s.indices i+2*(n*n)≤dest
    by_cases small:i=91063 ∨ i=91064
    · rw [sPtr _ small];exact (sFits _ small).trans (access.parentBelow.trans fit)
    · have large:i=120002 ∨ i=120003:=by tauto
      rw [bPtr _ large];exact (bFits _ large).trans (original.trans (carry.frontier.trans fit))
  · intro i hi
    change readMatrix s.memory (s.indices i) n=readMatrix sel.memory (sel.indices i) n
    rw [bPtr _ hi]
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (sel.indices 31) _ _ (bFits _ hi)
    intro j hj
    exact (tr.memory j (hj.trans_le (original.trans carry.frontier))).trans (carry.protectedMemory j (hj.trans_le original))
  · intro i hi
    change readMatrix s.memory (s.indices i) n=_
    rw [sPtr _ hi]
    exact NLARootSeedTriangularViews.readMatrix_prefix_eq n _ (par.indices 31) _ _ (sFits _ hi)
      (fun j hj=>(tr.memory j (hj.trans_le access.parentBelow)).trans (access.original j hj))

end NLARootAssemblyBasisWrite
end
