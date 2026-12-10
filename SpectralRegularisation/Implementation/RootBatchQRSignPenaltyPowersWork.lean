module

public import SpectralRegularisation.Implementation.RootBatchQRSignPowerFrameWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyRadixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed NLARootLocalStagePotential
def meshDivide : Program:=[.div 131163 90000 131160 1,.halt]
def meshDivided (s:MachineState):MachineState:={s with pc:=1,registers:=Function.update s.registers 131163 (s.registers 90000/s.registers 131160)}
def proxyPowers:=sequenceProgram (qrParameterPower (.inl 2) 184001 131160) (sequenceProgram (qrParameterPower (.inl 2) 131161 131161)
  (sequenceProgram (qrParameterPower (.inr 131161) 130800 131162) meshDivide))

theorem compute_proxy_scalars (p:Parameters) (a:MachineState) (pc:a.pc=0) (n:a.indices 130800=p.n) (pb:a.indices 184001=penaltyBits p.n p.L)
    (bits:a.indices 131161=fieldBits p) (delta:a.registers 90000=p.delta):
    ∃ t f,execute proxyPowers t a=some f ∧ Halted proxyPowers f ∧ t≤3*penaltyBits p.n p.L+3*fieldBits p+3*p.n+34 ∧
      f.registers 131160=(penaltyHeight p:ℝ) ∧ f.registers 131161=((2^fieldBits p:ℕ):ℝ) ∧ f.registers 131162=((2^fieldBits p:ℕ):ℝ)^p.n ∧
      f.registers 131163=penaltyMesh p ∧ f.memory=a.memory ∧ ∀ k,(k<178210 ∨ 178213<k) → f.indices k=a.indices k:=by
  obtain ⟨h,go,hg,v0,m0,i0,r0⟩:=sign_parameter_power_frame a pc (.inl 2) 184001 131160 (by decide)
  let c:={h with pc:=0}
  obtain ⟨g,eg,gh,v1,m1,i1,r1⟩:=sign_parameter_power_frame c rfl (.inl 2) 131161 131161 (by decide)
  let d:={g with pc:=0}
  obtain ⟨z,ez,zh,v2,m2,i2,r2⟩:=sign_parameter_power_frame d rfl (.inr 131161) 130800 131162 (by decide)
  let e:={z with pc:=0}
  have k1 : c.indices 131161=fieldBits p:=(i0 _ (by decide)).trans bits
  have k2 : d.indices 130800=p.n:=(i1 _ (by decide)).trans ((i0 _ (by decide)).trans n)
  have height : h.registers 131160=(penaltyHeight p:ℝ):=by rw [v0,pb];simp [qrBaseValue,penaltyHeight]
  have radix : g.registers 131161=((2^fieldBits p:ℕ):ℝ):=by rw [v1,k1];simp [qrBaseValue]
  have qrad : d.registers 131161=((2^fieldBits p:ℕ):ℝ):=radix
  have width : e.registers 131162=((2^fieldBits p:ℕ):ℝ)^p.n:=by change z.registers 131162=_;rw [v2,k2];simp [qrBaseValue,qrad]
  have hh : e.registers 131160=(penaltyHeight p:ℝ):=(r2 _ (by decide) (by decide)).trans ((r1 _ (by decide) (by decide)).trans height)
  have rd : e.registers 131161=((2^fieldBits p:ℕ):ℝ):=(r2 _ (by decide) (by decide)).trans radix
  have de : e.registers 90000=p.delta:=(r2 _ (by decide) (by decide)).trans ((r1 _ (by decide) (by decide)).trans ((r0 _ (by decide) (by decide)).trans delta))
  have ne : e.registers 131160≠0:=by rw [hh];simp [penaltyHeight]
  have ex : execute meshDivide 1 e=some (meshDivided e):=by simp [execute,step,meshDivide,meshDivided,e,show z.registers 131160≠0 from ne]
  have endH : Halted meshDivide (meshDivided e):=rfl
  have run:=execute_sequence _ _ _ _ _ _ _ go hg (execute_sequence _ _ _ _ _ _ _ eg gh (execute_sequence _ _ _ _ _ _ _ ez zh ex))
  have stop:=halted_sequence (qrParameterPower (.inl 2) 184001 131160) _ _ (halted_sequence (qrParameterPower (.inl 2) 131161 131161) _ _ (halted_sequence (qrParameterPower (.inr 131161) 130800 131162) _ _ endH))
  refine ⟨_,_,run,stop,by rw [pb,k1,k2];omega,?_,?_,?_,?_,m2.trans (m1.trans m0),?_⟩
  · change (meshDivided e).registers 131160=_;simpa [meshDivided] using hh
  · change (meshDivided e).registers 131161=_;simpa [meshDivided] using rd
  · change (meshDivided e).registers 131162=_;simpa [meshDivided] using width
  · change (meshDivided e).registers 131163=_;simp [meshDivided,hh,de,penaltyHeight,penaltyMesh]
  · intro k range;exact (i2 _ range).trans ((i1 _ range).trans (i0 _ range))
end NLARootBatch.Proxy
end
