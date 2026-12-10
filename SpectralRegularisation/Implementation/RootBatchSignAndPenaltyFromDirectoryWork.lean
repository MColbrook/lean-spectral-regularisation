module

public import SpectralRegularisation.Implementation.RootBatchProtectedFreshProxyWork
public import SpectralRegularisation.Implementation.RootBatchQRSignRetainOriginalCachesWork
public import SpectralRegularisation.Implementation.RootBatchRetainedSortedSourceAfterUpdateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.MomentConstruction NLARootBatch.LaneGuard NLARootBatch.Proxy NLABalancedRecoveryStageSequence
def prepareSignsAndProxy:=sequenceProgram signSetupOnGrams proxyAfterSigns
theorem prepare_signs_and_proxy {p:Parameters}{A base:CMatrix p.n}{j F:ℕ}{ref ready sel a:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(pc:a.pc=0)
    (energy:frob (physicalE p.n a)≤p.delta)(order:a.indices 130800=p.n)(depth:a.indices 91010=p.L)(δ:a.registers 90000=p.delta)
    (live:a.indices 118000+2*(p.n*p.n)≤a.indices 31):
    let level:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lv:=orderedLevel level
    a.indices 180000=p.n → SourceView p.n level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) F a →
    SignGroupDirectory lv a →
    ∃t f M,execute prepareSignsAndProxy t a=some f ∧ Halted prepareSignsAndProxy f ∧
      t≤525500*p.n^2*p.L+8+7*(signSetupSaves.length+proxySetupSaves.length) ∧
      StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M f ∧ f.registers 131163=penaltyMesh p ∧
      (∀s,∀i<p.n,∀j<p.n,-(penaltyHeight p:ℤ)≤M s i j ∧ M s i j≤(penaltyHeight p:ℤ)) ∧
      (∀s,∀i j:Fin p.n,|penaltyMesh p*(M s i.val j.val:ℝ)-part s (physicalE p.n a i j)|≤penaltyMesh p) ∧
      OriginalReferenceCaches f level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) F ∧ SignGroupDirectory lv f ∧
      f.indices 179060=a.indices 31 ∧ f.indices 179061=signGroupArena (a.indices 31) p.n (groupCount lv) p.n ∧
      f.indices 31=proxyBook p.n (proxyBook p.n (signGroupArena (f.indices 179061) p.n (groupCount lv) p.n)) ∧
      (∀side:Bool,a.indices 31≤f.indices (colSlot side) ∧ a.indices 31≤f.indices (biasSlot side)) ∧
      (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀k,k∈signSetupSaves → f.indices k=a.indices k ∧ f.registers k=a.registers k) ∧
      ∀ k,k∈[114003,114352,120002,120003,120004,178110,178111,178240,178241,180000,180012,180013,183040,183041] → f.indices k=a.indices k:=by
  intro level lv dim source dir
  obtain ⟨u,b,run,hb,bill,sign,d0,first,second,btop,old,keep,ptrs⟩:=sign_setup_saves obs flag pc dim source dir
  let h:MachineState:={b with pc:=0}
  have up:a.indices 31≤h.indices 31:=by change _≤b.indices 31;rw [btop,second];unfold signGroupArena;omega
  have ep:h.indices 118000=a.indices 118000:=(keep _ (by decide)).1
  have hv:physicalE p.n h=physicalE p.n a:=by
    unfold physicalE;rw [ep];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ old (by simpa [Nat.mul_assoc] using live)
  obtain ⟨v,c,M,ex,hc,price,planes,mesh,range,approx,ctop,cold,places,ps⟩:=
    prepared_proxy_saves p h rfl (hv.symm ▸ energy) ((keep _ (by decide)).1.trans order)
      ((keep _ (by decide)).1.trans depth) ((keep _ (by decide)).2.trans δ) (ep.symm ▸ live.trans up)
  let f:=relocateState signSetupOnGrams.length c
  have gain:h.indices 31≤f.indices 31:=by change _≤c.indices 31;rw [ctop];unfold proxyBook;omega
  have pp(i:ℕ)(hi:i∈proxySetupSaves):f.indices i=b.indices i:=(ps i hi).1
  have cr:OriginalReferenceCaches f level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) F:=
    sign.transport gain cold (fun i hi=>pp _ (by simp [retainedSigningPorts,proxySetupSaves] at hi ⊢;omega))
  have dr:=d0.retain (pp _ (by decide)) (pp _ (by decide)) gain cold
  have sc (i:ℕ)(hi:i∈signSetupSaves):i∈proxySetupSaves:=List.mem_append.mpr (Or.inl hi)
  have last:f.indices 179061=b.indices 179061:=pp _ (by decide)
  refine ⟨_,f,M,execute_sequence _ _ _ _ _ _ _ run hb ex,halted_sequence _ _ _ hc,?_,
    ⟨planes.dim,planes.kb,planes.bias,planes.radix,planes.width,planes.tables,planes.cols,planes.biases⟩,mesh,range,?_,cr,dr,
    (pp _ (by decide)).trans first,last.trans second,?_,?_,fun x hx=>(cold _ (hx.trans_le up)).trans (old x hx),?_,?_⟩
  · have eq:525500*p.n^2*p.L=520000*p.n^2*p.L+5500*p.n^2*p.L:=by ring
    rw [eq];omega
  · simpa only [hv] using approx
  · exact ctop.trans (congrArg (fun z=>proxyBook p.n (proxyBook p.n z)) (btop.trans (by rw [last])))
  · exact fun side=>⟨up.trans (places side).1,up.trans (places side).2⟩
  · intro k hk; exact ⟨((ps k (sc k hk)).1).trans (keep k hk).1,((ps k (sc k hk)).2).trans (keep k hk).2⟩
  · intro k hk;exact (pp k (by simp [proxySetupSaves] at hk ⊢;omega)).trans (ptrs k hk)
end NLARootBatch.Packed
end
