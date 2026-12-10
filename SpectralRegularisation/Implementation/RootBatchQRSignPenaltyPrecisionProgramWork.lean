module

public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyWidthWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyPowersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed NLARootLocalStagePotential
def proxySetupPrecision:=sequenceProgram proxyBitProgram proxyPowers
theorem setup_original_penalty_precision (p:Parameters) (a:MachineState) (pc:a.pc=0)
    (n:a.indices 130800=p.n) (L:a.indices 91010=p.L) (d:a.registers 90000=p.delta):
    ∃ t f,execute proxySetupPrecision t a=some f ∧ Halted proxySetupPrecision f ∧
      t≤3*Nat.clog 2 (2*p.n*(1+p.L))+3*Nat.clog 2 (4*p.n)+3*penaltyBits p.n p.L+3*fieldBits p+3*p.n+65 ∧
      f.indices 131161=fieldBits p ∧ f.registers 131160=(penaltyHeight p:ℝ) ∧ f.registers 131161=((2^fieldBits p:ℕ):ℝ) ∧
      f.registers 131162=((2^fieldBits p:ℕ):ℝ)^p.n ∧ f.registers 131163=penaltyMesh p ∧ f.memory=a.memory ∧
      f.indices 130800=p.n ∧ f.indices 118000=a.indices 118000 ∧ f.indices 31=a.indices 31:=by
  obtain ⟨u,h,go,hg,ct,pen,field,mem,reg,ix⟩:=compute_penalty_bits p a pc n L
  let c:={h with pc:=0}
  have cd:c.indices 130800=p.n:=(ix 130800 (by decide) (by decide) (by decide)).trans n
  obtain ⟨v,f,ex,hh,ut,height,radix,width,mesh,cm,idx⟩:=compute_proxy_scalars p c rfl cd pen field ((congrFun reg 90000).trans d)
  have whole:=execute_sequence _ _ _ _ _ _ _ go hg ex
  have initial31 : h.indices 31=a.indices 31:=by
    apply execute_keeps_index _ _ _ _ _ _ go;unfold programKeepsIndex;decide +kernel
  exact ⟨_,_,whole,halted_sequence _ _ _ hh,by omega,(idx 131161 (by decide)).trans field,height,radix,width,mesh,cm.trans mem,
    (idx 130800 (by decide)).trans cd,(idx 118000 (by decide)).trans (ix 118000 (by decide) (by decide) (by decide)),(idx 31 (by decide)).trans initial31⟩
end NLARootBatch.Proxy
end
