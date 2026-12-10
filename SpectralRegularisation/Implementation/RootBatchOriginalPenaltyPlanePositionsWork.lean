module

public import SpectralRegularisation.Implementation.RootBatchQRSignActualPenaltyPairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15500
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed NLARootLocalStagePotential
theorem install_proxy_pair_above_front (p:Parameters) (E:CMatrix p.n) (small:frob E≤p.delta) (a:MachineState) (pc:a.pc=0)
    (n:a.indices 130800=p.n) (kb:a.indices 131161=fieldBits p) (mesh:a.registers 131163=penaltyMesh p)
    (shift:a.registers 131160=(penaltyHeight p:ℝ)) (radix:a.registers 131161=((2^fieldBits p:ℕ):ℝ))
    (width:a.registers 131162=((2^fieldBits p:ℕ):ℝ)^p.n) (live:a.indices 118000+2*(p.n*p.n)≤a.indices 31)
    (src:∀ i j:Fin p.n,proxySourceWord a p.n i j=E i j) :
    ∃ t f M,execute actualProxyPair t a=some f ∧ Halted actualProxyPair f ∧ t≤proxyPlanePrice p+1+proxyPlanePrice p ∧
      StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M f ∧ f.registers 131163=penaltyMesh p ∧
      (∀ side,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤M side i j ∧ M side i j≤(penaltyHeight p:ℤ)) ∧
      (∀ side,∀ i j:Fin p.n,|penaltyMesh p*(M side i.val j.val:ℝ)-part side (E i j)|≤penaltyMesh p) ∧
      f.indices 31=proxyBook p.n (proxyBook p.n (a.indices 31)) ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      f.indices 118000=a.indices 118000 ∧ ∀ side:Bool,a.indices 31≤f.indices (colSlot side) ∧ a.indices 31≤f.indices (biasSlot side):=by
  obtain ⟨u,h,M,go,hg,clock,first,range₁,acc₁,c₁,b₁,end₁,mem₁,ix₁,reg₁⟩:=
    install_original_proxy_plane p E small false a pc n kb mesh shift radix live src
  let c:={h with pc:=0}
  have oldle:a.indices 31≤h.indices 31:=by rw [end₁];unfold proxyBook;omega
  have hp:c.indices 118000=a.indices 118000:=ix₁ 118000 (by decide) (by decide) (by decide)
  have dim:c.indices 130800=p.n:=(ix₁ 130800 (by decide) (by decide) (by decide)).trans n
  have bits:c.indices 131161=fieldBits p:=(ix₁ 131161 (by decide) (by decide) (by decide)).trans kb
  have me:c.registers 131163=penaltyMesh p:=(reg₁ 131163 (by decide)).trans mesh
  have hi:c.registers 131160=(penaltyHeight p:ℝ):=(reg₁ 131160 (by decide)).trans shift
  have rd:c.registers 131161=((2^fieldBits p:ℕ):ℝ):=(reg₁ 131161 (by decide)).trans radix
  have pow:c.registers 131162=((2^fieldBits p:ℕ):ℝ)^p.n:=(reg₁ 131162 (by decide)).trans width
  have live₂:c.indices 118000+2*(p.n*p.n)≤c.indices 31:=by rw [hp];exact live.trans oldle
  obtain ⟨v,f,K,ex,hh,bill,second,range₂,acc₂,c₂,b₂,end₂,mem₂,ix₂,reg₂⟩:=
    install_original_proxy_plane p E small true c rfl dim bits me hi rd live₂ (fun i j=>(proxy_source_under_frame p.n hp live mem₁ i j).trans (src i j))
  have next:c.indices 31≤f.indices 31:=by rw [end₂];unfold proxyBook;omega
  have cx:f.indices (colSlot false)=h.indices (colSlot false):=ix₂ _ (by decide) (by decide) (by decide)
  have bx:f.indices (biasSlot false)=h.indices (biasSlot false):=ix₂ _ (by decide) (by decide) (by decide)
  have cb:h.indices (colSlot false)+p.n≤h.indices 31:=by rw [c₁,end₁];unfold proxyBook;omega
  have bb:h.indices (biasSlot false)+p.n≤h.indices 31:=by rw [b₁,end₁];unfold proxyBook;omega
  let mat:=fun side:Bool=>if side then K else M
  have both:StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) mat f:=by
    refine ⟨(ix₂ 130800 (by decide) (by decide) (by decide)).trans dim,(ix₂ 131161 (by decide) (by decide) (by decide)).trans bits,?_,?_,?_,?_,?_,?_⟩
    · simpa using (reg₂ 131160 (by decide)).trans hi
    · exact (reg₂ 131161 (by decide)).trans rd
    · exact (reg₂ 131162 (by decide)).trans pow
    · intro side;cases side
      · rw [cx,bx];exact first.transport _ cb bb mem₂
      · exact second
    · intro side;cases side
      · rw [cx];exact cb.trans next
      · rw [c₂,end₂];unfold proxyBook;omega
    · intro side;cases side
      · rw [bx];exact bb.trans next
      · rw [b₂,end₂];unfold proxyBook;omega
  refine ⟨_,_,mat,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by omega,⟨both.dim,both.kb,both.bias,both.radix,both.width,both.tables,both.cols,both.biases⟩,
    (reg₂ 131163 (by decide)).trans me,fun side=>by cases side;exact range₁;exact range₂,
    fun side=>by cases side;exact acc₁;exact acc₂,end₂.trans (congrArg (proxyBook p.n) end₁),
    fun z hz=>(mem₂ z (hz.trans_le oldle)).trans (mem₁ z hz),(ix₂ 118000 (by decide) (by decide) (by decide)).trans hp,?_⟩
  intro side;cases side
  · change a.indices 31≤f.indices (colSlot false) ∧ a.indices 31≤f.indices (biasSlot false)
    rw [cx,bx,c₁,b₁];constructor <;> omega
  · change a.indices 31≤f.indices (colSlot true) ∧ a.indices 31≤f.indices (biasSlot true)
    rw [c₂,b₂];have le:a.indices 31≤c.indices 31:=oldle;constructor <;> omega
end NLARootBatch.Proxy
end
