module


public import SpectralRegularisation.Implementation.RootAssemblyGuardedGatherWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralBasisOrderedProvenanceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn
  NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement NLARootAssemblyShiftWrite NLARootLiteralFirstSelection NLARootAssemblyFirstStop

/-- Assemble the complete two basis fields in the literal parent's private
four-stride view. The original operands, return cursor, and adaptive shift
are preserved for the following triangular perturbation writes. -/
theorem compute_private_bases {n m:ℕ} (hm:m≤n) (hn:0<n) (a:ℕ) (A:CMatrix n)
    (sel par old last:MachineState) (δ:ℝ) (e:Fin m ↪ Fin n) (mono:StrictMono e)
    (rng:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2)
    (access:Access n m par (viewpoint a old)) (tr:NeededTransport a old last)
    (cursor:(viewpoint a old).indices 31=(viewpoint a old).indices 150100+words (n-m))
    (selection:BasisSelection n sel (viewpoint a last))
    (yp:(viewpoint a last).indices 150136=basisBase n (n-m) ((viewpoint a old).indices 150100))
    (zp:(viewpoint a last).indices 150137=basisBase n (n-m) ((viewpoint a old).indices 150100)+2*(n*n))
    (ym:basisProductAt n a 150136 last=readMatrix par.memory (par.indices 91064) n*matrix n sel 120002)
    (zm:basisProductAt n a 150137 last=matrix n sel 120003*readMatrix par.memory (par.indices 91063) n)
    (z:ℂ) (measured:MeasuredOutput hm A δ sel par e (response 0 a (n-m) old) z)
    (ev:∀ i:Fin n,readComplex (viewpoint a last).memory
      (NLARootAssemblySpectrumWrite.base n (n-m) ((viewpoint a old).indices 150100)) i.val=
      (assembledOutput hm A sel par e (response 0 a (n-m) old) z).eigenvalues i):
    let addr:=NLARootAssemblySpectrumWrite.base n (n-m) ((viewpoint a old).indices 150100)
    let o:=assembledOutput hm A sel par e (response 0 a (n-m) old) z
    ∃ k solved,execute (instructions 0 0 (protectShift gatherAndStore)) (3*k) {last with pc:=0}=some solved ∧
      Halted (instructions 0 0 (protectShift gatherAndStore)) solved ∧ k≤3200*(n+1)^3+1406 ∧
      NeededTransport a old solved ∧ solved.registers (bank 0 8)=last.registers (bank 0 8) ∧
      solved.registers (bank 0 13)=last.registers (bank 0 13) ∧
      (∀ i:Fin n,readComplex (viewpoint a solved).memory addr i.val=o.eigenvalues i) ∧
      readMatrix (viewpoint a solved).memory (addr+2*n) n=o.eigenbasis ∧
      readMatrix (viewpoint a solved).memory (addr+2*n+2*(n*n)) n=o.inverseEigenbasis:=by
  intro addr o
  let s:=viewpoint a last
  let d:=n-m
  have y:s.indices 150136=addr+2*n:=yp
  have zz:s.indices 150137=addr+2*n+2*(n*n):=zp
  have step:s.indices 150137=s.indices 150136+2*(n*n):=by rw [y,zz]
  have source:=physical_operands a par old last access tr cursor yp
  have listed (i:Fin n):NLAPolynomialDegree.readComplex s.memory (s.indices 150136-2*n) i.val=o.eigenvalues i:=by
    rw [y,Nat.add_sub_cancel]
    exact ev i
  obtain ⟨k,out,eo,ho,ck,right,left,mem,idx,re,im⟩:=protected_gather_and_store hm hn A sel par s e _ z δ mono rng measured selection source step (by rw [y];omega) listed ym zm
  obtain ⟨solved,ey,hy,sim,_⟩:=run_private 0 a (protectShift gatherAndStore) {s with pc:=0} {last with pc:=0} out k
    (viewpoint_sim a last tr.offset tr.stride) eo ho
  have same:(viewpoint a solved).memory=out.memory:=by
    funext j
    change solved.memory (a+4*j)=_
    simpa only [Fin.val_zero,Nat.add_zero] using sim.memory j
  have before:(viewpoint a old).indices 31≤s.indices 150136:=by
    rw [y,cursor]
    change (viewpoint a old).indices 150100+words d≤(viewpoint a old).indices 150100+words d+4*(n*n)+2*n
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have transport:NeededTransport a old solved:=by
    refine ⟨by simpa using sim.offset,sim.stride,?_,?_⟩
    · intro i hi ne;exact (sim.idx i).trans ((idx i (Or.inl hi)).trans (tr.indices i hi ne))
    · intro j low
      rw [same]
      exact (mem _ (low.trans_le before)).trans (tr.memory j low)
  have kc:=gather_store_clock hm
  refine ⟨_,_,ey,hy,by omega,transport,(sim.regs 8).trans re,(sim.regs 13).trans im,?_,?_,?_⟩
  · intro i
    rw [same]
    have low (j:ℕ) (hj:j<2*n):out.memory (addr+j)=s.memory (addr+j):=mem _ (by rw [y];omega)
    have hi:=i.isLt
    have rr:=low (2*i.val) (by omega)
    have ii:=low (2*i.val+1) (by omega)
    have wordsEq:readComplex out.memory addr i.val=readComplex s.memory addr i.val:=
      congrArg₂ Complex.mk rr (by simpa only [Nat.add_assoc] using ii)
    exact wordsEq.trans (ev i)
  · rw [same,←y];exact right
  · rw [same,←zz];exact left

end NLARootAssemblyGridOrigin
end
