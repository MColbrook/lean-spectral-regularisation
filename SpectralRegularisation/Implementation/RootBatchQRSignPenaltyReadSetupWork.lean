module

public import SpectralRegularisation.Implementation.RootBatchPenaltyInstallPartWork
public import SpectralRegularisation.Implementation.RootBatchQRSignFramePhaseCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed NLARootLocalStagePotential
def proxyReadArgs (imag:Bool):List Assignment:=[
  .literal 184005 0,.literal 184006 (if imag then 1 else 0),.literal 131072 2,.add 131071 118000 184006,
  .literal 131074 0,.literal 131045 0,.add 131012 131161 184005,.add 131040 130800 184005,.add 131041 130800 184005,
  .mul 131070 130800 130800,.add 131073 31 184005,.add 131042 31 184005,.add 131043 31 131070,
  .add 131044 131043 130800,.add (colSlot imag) 131044 184005,.add (biasSlot imag) 131043 184005,.add 31 131044 130800]
def proxyReadScalar : Program:=[.copy 131027 131163 1,.copy 131028 131160 2,.copy 131029 131161 3,.copy 131042 131160 4,.copy 131041 131161 5,.halt]
def proxyReadScalarState (s:MachineState):MachineState:=
  let r1:=Function.update s.registers 131027 (s.registers 131163)
  let r2:=Function.update r1 131028 (s.registers 131160)
  let r3:=Function.update r2 131029 (s.registers 131161)
  let r4:=Function.update r3 131042 (s.registers 131160)
  {s with pc:=5,registers:=Function.update r4 131041 (s.registers 131161)}
def proxyReadSetup (imag:Bool):=sequenceProgram (program (proxyReadArgs imag)) proxyReadScalar
def proxyBook (n b:ℕ):=b+n*n+2*n
def proxySourceWord (a:MachineState) (n:ℕ) (i j:Fin n):ℂ:=NLAPolynomialDegree.readComplex a.memory (a.indices 118000) (i.val*n+j.val)

theorem set_proxy_read_fields (p:Parameters) (imag:Bool) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 130800=p.n) (bits:a.indices 131161=fieldBits p) (mesh:a.registers 131163=penaltyMesh p)
    (shift:a.registers 131160=(penaltyHeight p:ℝ)) (radix:a.registers 131161=((2^fieldBits p:ℕ):ℝ))
    (live:a.indices 118000+2*(p.n*p.n)≤a.indices 31) :
    ∃ f,execute (proxyReadSetup imag) 23 a=some f ∧ Halted (proxyReadSetup imag) f ∧ InstallPorts p f ∧
      (∀ i j:Fin p.n,QuantArray.atWord f (i.val*p.n+j.val)=part imag (proxySourceWord a p.n i j)) ∧
      f.indices 131073=a.indices 31 ∧ f.indices 131043=a.indices 31+p.n*p.n ∧ f.indices 131044=a.indices 31+p.n*p.n+p.n ∧
      f.indices 31=proxyBook p.n (a.indices 31) ∧ f.indices (colSlot imag)=f.indices 131044 ∧ f.indices (biasSlot imag)=f.indices 131043 ∧ f.memory=a.memory:=by
  obtain ⟨go,hh,_⟩:=program_correct (proxyReadArgs imag) a pc
  let c:={run (proxyReadArgs imag) a with pc:=0}
  have ex : execute proxyReadScalar 5 c=some (proxyReadScalarState c):=by simp [execute,step,proxyReadScalar,proxyReadScalarState,c]
  have stop : Halted proxyReadScalar (proxyReadScalarState c):=rfl
  let f:=relocateState (program (proxyReadArgs imag)).length (proxyReadScalarState c)
  have idx (k:ℕ):f.indices k=(run (proxyReadArgs imag) a).indices k:=rfl
  have cm : f.memory=a.memory:=run_memory _ _
  have fields : f.indices 131074=0 ∧ f.indices 131012=fieldBits p ∧ f.indices 131070=p.n*p.n ∧ f.indices 131071=a.indices 118000+(if imag then 1 else 0) ∧
    f.indices 131072=2 ∧ f.indices 131073=a.indices 31 ∧ f.indices 131045=0 ∧ f.indices 131040=p.n ∧ f.indices 131041=p.n ∧
    f.indices 131042=a.indices 31 ∧ f.indices 131043=a.indices 31+p.n*p.n ∧ f.indices 131044=a.indices 31+p.n*p.n+p.n ∧
    f.indices 31=proxyBook p.n (a.indices 31) ∧ f.indices (colSlot imag)=a.indices 31+p.n*p.n+p.n ∧ f.indices (biasSlot imag)=a.indices 31+p.n*p.n:=by
    cases imag <;> simp [idx,proxyReadArgs,run,applyAssignment,destination,value,dim,bits,colSlot,biasSlot,proxyBook,two_mul,Nat.add_assoc]
  rcases fields with ⟨first,kb,count,src,stride,top,zero,height,wd,pq,bp,cp,fin,col,bias⟩
  have cr : c.registers=a.registers:=run_reals _ _
  have scalar : f.registers 131027=penaltyMesh p ∧ f.registers 131028=(penaltyHeight p:ℝ) ∧ f.registers 131029=(2:ℝ)^(fieldBits p) ∧
    f.registers 131042=(penaltyHeight p:ℝ) ∧ f.registers 131041=((2^fieldBits p:ℕ):ℝ):=by
    simp [f,relocateState,proxyReadScalarState,cr,mesh,shift,radix]
  rcases scalar with ⟨me,sh,ra,hs,rd⟩
  have room (i:ℕ) (hi:i<p.n*p.n):f.indices 131071+i*f.indices 131072<f.indices 131073:=by rw [src,stride,top];cases imag <;> simp <;> omega
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ stop,⟨first,kb,me,sh,ra,count,room,zero,height,wd,hs,rd,pq.trans top.symm,
    by rw [top,bp],by rw [bp,cp]⟩,?_,top,bp,cp,fin,col.trans cp.symm,bias.trans bp.symm,cm⟩
  · intro i j;unfold QuantArray.atWord;rw [src,stride,cm];cases imag <;> simp [part,proxySourceWord,NLAPolynomialDegree.readComplex,Nat.mul_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
end NLARootBatch.Proxy
end
