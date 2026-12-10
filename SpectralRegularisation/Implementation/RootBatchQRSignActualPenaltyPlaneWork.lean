module

public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyComponentFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed NLARootLocalStagePotential
def actualProxyPart (imag:Bool):=sequenceProgram (proxyReadSetup imag) (sequenceProgram realTable (proxyClose imag))
def proxyPlanePrice (p:Parameters):=p.n*p.n*(7*fieldBits p+26)+4*p.n+p.n*(15*p.n+12)+36
theorem install_original_proxy_plane (p:Parameters) (E:CMatrix p.n) (small:frob E≤p.delta) (imag:Bool) (a:MachineState) (pc:a.pc=0)
    (n:a.indices 130800=p.n) (kb:a.indices 131161=fieldBits p) (mesh:a.registers 131163=penaltyMesh p)
    (shift:a.registers 131160=(penaltyHeight p:ℝ)) (radix:a.registers 131161=((2^fieldBits p:ℕ):ℝ))
    (live:a.indices 118000+2*(p.n*p.n)≤a.indices 31) (src:∀ i j:Fin p.n,proxySourceWord a p.n i j=E i j) :
    ∃ t f M,execute (actualProxyPart imag) t a=some f ∧ Halted (actualProxyPart imag) f ∧ t≤proxyPlanePrice p ∧
      Resident (fieldBits p) p.n p.n (penaltyHeight p:ℤ) M (f.indices (colSlot imag)) (f.indices (biasSlot imag)) f.memory ∧
      (∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤M i j ∧ M i j≤(penaltyHeight p:ℤ)) ∧
      (∀ i j:Fin p.n,|penaltyMesh p*(M i.val j.val:ℝ)-part imag (E i j)|≤penaltyMesh p) ∧
      f.indices (colSlot imag)=a.indices 31+p.n*p.n+p.n ∧ f.indices (biasSlot imag)=a.indices 31+p.n*p.n ∧
      f.indices 31=proxyBook p.n (a.indices 31) ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,k∈partControlIndices → k≠colSlot imag → k≠biasSlot imag → f.indices k=a.indices k) ∧
      ∀ k,k∈partControlReals → f.registers k=a.registers k:=by
  obtain ⟨h,go,hg,args,words,old,bias,col,_,cp,bp,mem⟩:=set_proxy_read_fields p imag a pc n kb mesh shift radix live
  let c:={h with pc:=0}
  have qargs:InstallPorts p c:=⟨args.qfirst,args.kb,args.qe,args.qh,args.qd,args.count,args.rawLive,args.first,args.height,args.dim,args.hH,args.rd,args.src,args.apart,args.out⟩
  obtain ⟨u,g,M,mg,gh,uc,res,rang,accurate,keep⟩:=install_proxy_part p E small imag c rfl qargs (fun i j=>(words i j).trans (congrArg (part imag) (src i j)))
  let d:={g with pc:=0}
  obtain ⟨ex,hh,fr,fm,reg,fix⟩:=close_proxy_component imag d rfl
  let f:=relocateState (proxyReadSetup imag).length (relocateState realTable.length (NLANaturalIndexCode.run (proxyCloseArgs imag) d))
  have pass (k:ℕ) (i:k∈partControlIndices) : f.indices k=c.indices k:=(fix k (by simp [partControlIndices] at i;omega)).trans (proxy_table_control_indices mg k i)
  have sc :=pass (colSlot imag) (by cases imag <;> decide)
  have sb :=pass (biasSlot imag) (by cases imag <;> decide)
  have colval : f.indices (colSlot imag)=a.indices 31+p.n*p.n+p.n:=sc.trans (cp.trans col)
  have biasval : f.indices (biasSlot imag)=a.indices 31+p.n*p.n:=sb.trans (bp.trans bias)
  have nc : c.indices 130800=p.n:=(proxy_setup_index_frame imag go 130800 (by decide) (by cases imag <;> decide) (by cases imag <;> decide)).trans n
  have dx : d.indices 130800=p.n:=(proxy_table_control_indices mg 130800 (by decide)).trans nc
  have endd : d.indices (colSlot imag)=a.indices 31+p.n*p.n+p.n:=(proxy_table_control_indices mg _ (by cases imag <;> decide)).trans (cp.trans col)
  have last : f.indices 31=proxyBook p.n (a.indices 31):=by change (NLANaturalIndexCode.run (proxyCloseArgs imag) d).indices 31=_;rw [fr,dx,endd];unfold proxyBook;omega
  have memf : f.memory=g.memory:=fm
  refine ⟨_,f,M,execute_sequence _ _ _ _ _ _ _ go hg (execute_sequence _ _ _ _ _ _ _ mg gh ex),
    halted_sequence _ _ _ (halted_sequence _ _ _ hh),by unfold proxyPlanePrice;omega,?_,rang,accurate,colval,biasval,last,?_,?_,?_⟩
  · rw [sc,sb,memf,show c.indices (colSlot imag)=c.indices 131044 from cp,show c.indices (biasSlot imag)=c.indices 131043 from bp];exact res
  · intro x hx;exact (congrFun memf x).trans ((keep x (by change x<h.indices 131073;rw [old];exact hx)).trans (congrFun mem x))
  · intro k hk nc nb;exact (pass k hk).trans (proxy_setup_index_frame imag go k hk nc nb)
  · intro k hk;exact (congrFun reg k).trans ((proxy_table_control_reals mg k hk).trans (proxy_setup_real_frame imag go k hk))
end NLARootBatch.Proxy
end
