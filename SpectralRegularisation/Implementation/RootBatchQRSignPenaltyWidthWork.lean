module

public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyLogPrecisionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANaturalCeilLog NLARootLocalStagePotential
theorem compute_penalty_width (p:Parameters) (a:MachineState) (pc:a.pc=0) (x:a.indices 105=4*p.n) (pb:a.indices 184001=penaltyBits p.n p.L):
    ∃ f,execute proxyLogSecond (3*Nat.clog 2 (4*p.n)+11) a=some f ∧ Halted proxyLogSecond f ∧ f.indices 131161=fieldBits p ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧ ∀ k,106≤k → k≠131161 → k≠184003 → f.indices k=a.indices k:=by
  obtain ⟨g,go,hg,_,lg,_,_,_,_,_,_,me,rg,ix⟩:=ceilLogProgram_correct (4*p.n) a pc x
  let c:={g with pc:=0};have b:c.indices 184001=penaltyBits p.n p.L:=(ix 184001 (by decide) (by decide) (by decide) (by decide)).trans pb
  have log:c.indices 100=Nat.clog 2 (4*p.n):=lg
  obtain ⟨ex,hh,_⟩:=program_correct dimensionLogArgs c rfl
  have e:=execute_sequence _ _ _ _ _ _ _ go hg ex
  change execute proxyLogSecond (3*Nat.clog 2 (4*p.n)+5+1+5) a=_ at e
  rw [show 3*Nat.clog 2 (4*p.n)+5+1+5=3*Nat.clog 2 (4*p.n)+11 by omega] at e
  refine ⟨_,e,halted_sequence _ _ _ hh,?_,(run_memory _ _).trans me,(run_reals _ _).trans rg,?_⟩
  · change (run dimensionLogArgs c).indices 131161=_;simp [dimensionLogArgs,run,applyAssignment,destination,value,b,log,fieldBits,Nat.mul_comm]
  · intro k hi ne ns;apply (run_index_outside dimensionLogArgs c k ?_).trans (ix k (by omega) (by omega) (by omega) (by omega))
    intro e he eq;have cuts : ∀ y∈dimensionLogArgs,destination y=131161 ∨ destination y=184003:=by decide +kernel
    exact (cuts e he).elim (fun val=>ne (eq.trans val)) (fun val=>ns (eq.trans val))
def proxyBitProgram:=sequenceProgram proxyLogFirst proxyLogSecond
theorem compute_penalty_bits (p:Parameters) (a:MachineState) (pc:a.pc=0) (n:a.indices 130800=p.n) (lv:a.indices 91010=p.L):
    ∃ t f,execute proxyBitProgram t a=some f ∧ Halted proxyBitProgram f ∧ t≤3*Nat.clog 2 (2*p.n*(1+p.L))+3*Nat.clog 2 (4*p.n)+30 ∧
      f.indices 184001=penaltyBits p.n p.L ∧ f.indices 131161=fieldBits p ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,106≤k → k≠131161 → (k<184001 ∨ 184004<k) → f.indices k=a.indices k:=by
  obtain ⟨u,h,go,hh,ut,pb,x,m,r,idx⟩:=read_penalty_precision a pc p.n p.L n lv
  let c:={h with pc:=0};obtain ⟨f,ex,hg,kb,mem,reg,ix⟩:=compute_penalty_width p c rfl x pb
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ hg,by omega,(ix 184001 (by decide) (by decide) (by decide)).trans pb,kb,
    mem.trans m,reg.trans r,fun k hi ne safe=>(ix k hi ne (by omega)).trans (idx k hi safe)⟩
end NLARootBatch.Proxy
end
