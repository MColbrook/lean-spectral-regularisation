module

public import SpectralRegularisation.Implementation.RootBatchPenaltyContractionWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyPublishedHistoryWork

@[expose] public section

/-! Contract both resident transform outputs against the physical
left sign words. The signed imaginary component is multiplied by
the same physical penalty multiplier as the pending corrections. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Log NLABalancedRecoveryStageSequence

def basePorts : Program := [.indexLiteral 131108 0 1,.indexAdd 131102 131150 131108 2,
  .indexAdd 131103 130805 131108 3,.indexAdd 131113 130805 131108 4,.halt]
def linked (s : MachineState) : MachineState :=
  {s with pc:=4,indices:=Function.update (Function.update (Function.update (Function.update s.indices
    131108 0) 131102 (s.indices 131150)) 131103 (s.indices 130805)) 131113 (s.indices 130805)}
def savePair : Program := [.mul 131142 131144 131111 1,.mul 131143 131144 131101 2,
  .literal 131145 0 3,.sub 131143 131145 131143 4,.indexLiteral 131108 0 5,.indexAdd 131113 130806 131108 6,.halt]
def saved (s : MachineState) : MachineState :=
  let real:=s.registers 131144*s.registers 131111
  let imag:=s.registers 131144*s.registers 131101
  {s with
    pc := 6
    registers := Function.update (Function.update (Function.update (Function.update s.registers
      131142 real) 131143 imag) 131145 0) 131143 (0-imag)
    indices := Function.update (Function.update s.indices 131108 0) 131113 (s.indices 130806)}
def baseDot := sequenceProgram basePorts (sequenceProgram twoDots savePair)

theorem base_contraction (p : Parameters) (A : CMatrix p.n) (a : MachineState) (pc : a.pc=0)
    (n : a.indices 131100=p.n) (scale : a.registers 131144=2*nu p*p.radius)
    (r b : Fin p.n→ℝ) (real : ∀ i,r i=∑ j,(A i j).re*atReal p.n (a.indices 130806) a j)
    (imag : ∀ i,b i=∑ j,(A i j).im*atReal p.n (a.indices 130806) a j)
    (rword : ∀ i : Fin p.n,a.memory (a.indices 131150+i.val)=r i)
    (bword : ∀ i : Fin p.n,a.memory (a.indices 131150+p.n+i.val)=b i) :
    ∃ t f,execute baseDot t a=some f ∧ Halted baseDot f ∧ t≤16*p.n+27 ∧
      baseValue f=coefficient p A (realDirection (atReal p.n (a.indices 130805) a) (atReal p.n (a.indices 130806) a)) ∧
      f.indices 131113=a.indices 130806 ∧ f.memory=a.memory ∧
      (∀ i,(i<131102 ∨ (131109 ≤ i ∧ i≠131113)) → f.indices i=a.indices i) ∧
      (∀ i,(i<131101 ∨ 131112 ≤ i) → i≠131142 → i≠131143 → i≠131145 → f.registers i=a.registers i) := by
  let z:={linked a with pc:=0}
  have ez : execute basePorts 4 a=some (linked a):=by simp [execute,step,basePorts,linked,pc]
  have hz : Halted basePorts (linked a):=rfl
  have nz : z.indices 131100=p.n:=by simpa [z,linked] using n
  obtain ⟨t,g,ex,h,ct,left,right,mem,ix,reg⟩:=real_pair z rfl
  let w:={g with pc:=0}
  have ee : execute savePair 6 w=some (saved w):=by simp [execute,step,savePair,saved,w]
  have he : Halted savePair (saved w):=rfl
  have sub:=execute_sequence twoDots savePair z g (saved w) t 6 ex h ee
  have all:=execute_sequence basePorts (sequenceProgram twoDots savePair) a (linked a) _ 4 _ ez hz sub
  have done:=halted_sequence basePorts (sequenceProgram twoDots savePair) _ (halted_sequence twoDots savePair _ he)
  let u:=atReal p.n (a.indices 130805) a
  let v:=atReal p.n (a.indices 130806) a
  have lu : w.registers 131111=∑ i,r i*u i:=by
    simp only [dots,nz] at left
    rw [Finset.sum_range] at left
    exact left.trans (Finset.sum_congr rfl (fun i _=>congrArg (·*u i) (rword i)))
  have rv : w.registers 131101=∑ i,b i*u i:=by
    rw [nz,Finset.sum_range] at right
    exact right.trans (Finset.sum_congr rfl (fun i _=>congrArg (·*u i) (bword i)))
  have ws : w.registers 131144=2*nu p*p.radius:=(reg 131144 (by decide)).trans scale
  rw [nz] at ct
  refine ⟨_,_,all,done,by omega,?_,?_,mem,?_,?_⟩
  · change (⟨w.registers 131144*w.registers 131111,0-w.registers 131144*w.registers 131101⟩:ℂ)=_
    rw [lu,rv,ws,coefficient,packed_contraction A u v r b real imag]
    apply Complex.ext <;> simp
  · change (saved w).indices 131113=_
    simpa [saved,w,z,linked] using ix 130806 (by decide)
  · intro i hi
    change (saved w).indices i=a.indices i
    have clean : w.indices i=z.indices i:=ix i (by omega)
    simp [saved,clean,z,linked,show i≠131102 by omega,show i≠131103 by omega,
      show i≠131108 by omega,show i≠131113 by omega]
  · intro i hi h1 h2 h3
    change (saved w).registers i=a.registers i
    simp [saved,h1,h2,h3,w,reg i hi,z,linked]

end NLARootBatch.Proxy
end
