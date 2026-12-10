module

public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyFromPhysicalProxyWork
public import SpectralRegularisation.Implementation.RootBatchOriginalPenaltyPlanePositionsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed NLARootLocalStagePotential NLARootIndividualReference
theorem prepare_original_proxy_fresh (p:Parameters) (a:MachineState) (pc:a.pc=0) (small:frob (physicalE p.n a)≤p.delta)
    (n:a.indices 130800=p.n) (L:a.indices 91010=p.L) (d:a.registers 90000=p.delta)
    (live:a.indices 118000+2*(p.n*p.n)≤a.indices 31):
    ∃ t f M,execute prepareActualProxy t a=some f ∧ Halted prepareActualProxy f ∧ t≤5500*p.n^2*p.L ∧
      StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M f ∧ f.registers 131163=penaltyMesh p ∧
      (∀ s,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤M s i j ∧ M s i j≤(penaltyHeight p:ℤ)) ∧
      (∀ s,∀ i j:Fin p.n,|penaltyMesh p*(M s i.val j.val:ℝ)-part s (physicalE p.n a i j)|≤penaltyMesh p) ∧
      f.indices 31=proxyBook p.n (proxyBook p.n (a.indices 31)) ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      f.indices 118000=a.indices 118000 ∧ (∀side:Bool,a.indices 31≤f.indices (colSlot side) ∧ a.indices 31≤f.indices (biasSlot side)):=by
  obtain ⟨s,h,go,hg,cost,kb,hi,rd,pow,me,mem,dim,ep,front⟩:=setup_original_penalty_precision p a pc n L d
  let c:={h with pc:=0}
  have src (i j:Fin p.n):proxySourceWord c p.n i j=physicalE p.n a i j:=by
    apply Eq.trans _ (penalty_original_proxy_word p.n a i j)
    unfold proxySourceWord;change NLAPolynomialDegree.readComplex h.memory (h.indices 118000) _=_
    rw [mem,ep]
  have span:c.indices 118000+2*(p.n*p.n)≤c.indices 31:=by change h.indices 118000+2*(p.n*p.n)≤h.indices 31; rwa [ep,front]
  obtain ⟨v,f,M,ex,hh,vt,stored,mesh,rang,accurate,top,old,ptr,places⟩:=
    install_proxy_pair_above_front p (physicalE p.n a) small c rfl dim kb me hi rd pow span src
  have price:=observed_proxy_clock p
  change _+1+(_+1+_)≤5500*p.n^2*p.L at price
  refine ⟨_,_,M,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,?_,
    ⟨stored.dim,stored.kb,stored.bias,stored.radix,stored.width,stored.tables,stored.cols,stored.biases⟩,mesh,rang,accurate,
    top.trans (congrArg (fun q=>proxyBook p.n (proxyBook p.n q)) front),?_,ptr.trans ep,?_⟩
  · unfold proxyPlanePrice at vt;omega
  · intro z hz;exact (old z (show z<c.indices 31 from hz.trans_le front.symm.le)).trans (congrFun mem z)
  · intro side; have le:a.indices 31=c.indices 31:=front.symm;rw [le];exact places side
end NLARootBatch.Proxy
end
