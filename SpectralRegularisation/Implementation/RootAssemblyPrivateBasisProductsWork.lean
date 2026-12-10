module


public import SpectralRegularisation.Implementation.RootAssemblyWriteBasisProductsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisTrailingFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootAssemblyGridOrigin NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn NLARootAssemblyRetainedCollection NLAMatrixMemoryRefinement NLARootLocalStagePotential NLARootAssemblyShiftWrite
open Matrix

def basisProductAt (n a p:ℕ) (f:MachineState):CMatrix n:=readMatrix (viewpoint a f).memory ((viewpoint a f).indices p) n

theorem private_bases {n m:ℕ} (a:ℕ) (sel par f written:MachineState)
    {A:CMatrix n} {δ:ℝ} {seed:Program} {p:Parameters} (res:NLARootLiteralFirstSelection.Result n A δ seed p sel)
    (access:Access n m par (viewpoint a f)) (carry:BasisCarried n sel (viewpoint a f)) (tr:Transport a f written)
    (cursor:(viewpoint a f).indices 31=(viewpoint a f).indices 150100+words (n-m)):
    let d:=n-m
    let dest:=basisBase n d ((viewpoint a f).indices 150100)
    ∃ (t:ℕ) (last:MachineState),execute (instructions 0 0 bothBases) (3*t) {written with pc:=0}=some last ∧
      Halted (instructions 0 0 bothBases) last ∧ t≤100*(n+1)^3+32 ∧ NeededTransport a f last ∧
      (viewpoint a last).indices 150136=dest ∧ (viewpoint a last).indices 150137=dest+2*(n*n) ∧
      basisProductAt n a 150136 last=readMatrix par.memory (par.indices 91064) n*matrix n sel 120002 ∧
      basisProductAt n a 150137 last=matrix n sel 120003*readMatrix par.memory (par.indices 91063) n ∧
      (∀ j,j<dest ∨ dest+4*(n*n)≤j → (viewpoint a last).memory j=(viewpoint a written).memory j) ∧
      (∀ i,8≤ i → last.registers (bank 0 i)=written.registers (bank 0 i)):=by
  intro d dest
  let s:=viewpoint a written
  let v:=viewpoint a f
  have sources:=basis_sources a sel par f written res access carry tr cursor
  have nn:s.indices 150082=n:=sources.dimension
  have pp:s.indices 150100=v.indices 150100:=tr.indices _ (by decide) (by decide)
  have dd:s.indices 114013=d:=(tr.indices _ (by decide) (by decide)).trans access.childOrder
  have atDest:basisBase (s.indices 150082) (s.indices 114013) (s.indices 150100)=dest:=by rw [nn,dd,pp]
  have pre:v.indices 31≤dest:=by
    change v.indices 31=v.indices 150100+words d at cursor
    change v.indices 31≤v.indices 150100+words d+4*(n*n)+2*n
    rw [cursor];omega
  obtain ⟨t,out,ex,halt,ct,yp,zp,ym,zm,frame,idx,real⟩:=write_bases s (by
    intro i hi;rw [nn];exact sources.room i hi)
  obtain ⟨last,el,hl,sim,_⟩:=run_private 0 a bothBases {s with pc:=0} {written with pc:=0} out t
    (viewpoint_sim a written tr.offset tr.stride) ex halt
  have mem:(viewpoint a last).memory=out.memory:=by
    funext j;change last.memory (a+4*j)=_;simpa only [Fin.val_zero,Nat.add_zero] using sim.memory j
  have keep (j:ℕ) (hj:j<dest ∨ dest+4*(n*n)≤j):(viewpoint a last).memory j=s.memory j:=by
    rw [mem];apply frame;rw [atDest,nn];omega
  have yptr:(viewpoint a last).indices 150136=dest:=(sim.idx _).trans (yp.trans atDest)
  have zptr:(viewpoint a last).indices 150137=dest+2*(n*n):=by
    rw [show (viewpoint a last).indices 150137=out.indices 150137 from sim.idx _,zp,atDest,nn]
  refine ⟨_,_,el,hl,nn ▸ ct,?_,yptr,zptr,?_,?_,keep,fun i hi=>(sim.regs i).trans (real i hi)⟩
  · refine ⟨by simpa using sim.offset,sim.stride,?_,?_⟩
    · intro i hi ne
      have high:47200≤ i:=by rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have outside:i < 150130 ∨ 150137 < i:=by rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (sim.idx i).trans ((idx i high outside).trans (tr.indices i (by omega) ne))
    · intro j hj;exact (keep j (Or.inl (lt_of_lt_of_le hj pre))).trans (tr.memory j hj)
  · unfold basisProductAt;rw [mem,yptr]
    rw [atDest,nn] at ym
    exact ym.trans (congrArg₂ (·*·) (sources.similarity _ (Or.inr rfl)) (sources.basis _ (Or.inl rfl)))
  · unfold basisProductAt;rw [mem,zptr]
    rw [atDest,nn] at zm
    exact zm.trans (congrArg₂ (·*·) (sources.basis _ (Or.inr rfl)) (sources.similarity _ (Or.inl rfl)))

end NLARootAssemblyBasisWrite
end
