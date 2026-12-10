module

public import SpectralRegularisation.Implementation.RootAssemblyQRNormBracketPrepWork
public import SpectralRegularisation.Implementation.RootAssemblyQRBracketGridWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAPositivePowerBisectionMachine

def normBracket:Program:=sequenceProgram bracketPrep bisectionProgram

/-- A single fixed ordinary program reads the squared residual and the
precision. The analytic r appears only in the correctness statement. -/
theorem norm_bracket (s:MachineState) (b:ℕ) (r:ℝ) (start:s.pc=0) (bits:s.indices 104=b)
    (input:s.registers 10=r^2) (away:(4/5:ℝ)*((2:ℝ)^b)⁻¹≤r) (cap:r≤4):
    ∃ (t:ℕ) (f:MachineState),execute normBracket t s=some f ∧ Halted normBracket f ∧
      t≤552*b+290 ∧ 0<f.registers 14 ∧ r≤f.registers 14 ∧
      f.registers 14≤(1+(((2:ℝ)^b)⁻¹)^10)*r ∧ f.memory=s.memory ∧
      (∀ (i : ℕ), 103 ≤ i → f.indices i=s.indices i) ∧ (∀ (i : ℕ), 18 ≤ i → f.registers i=s.registers i):=by
  obtain ⟨ex,halt,K,exp,targ,lo,hi,mem,idx,regs⟩:=bracket_prep s start
  obtain ⟨pos,below,grid⟩:=upper_norm_grid b r away cap
  rw [bits] at K
  rw [input] at lo targ
  have rp:0<r:=by
    have h:0<((2:ℝ)^b)⁻¹:=by positivity
    linarith only [away,h]
  let a:=bracketReady s
  have lowa:a.registers 13=r^2/4:=lo
  have higha:a.registers 14=4:=hi
  obtain ⟨u,g,eb,hb,lp,lr,ur,rel,gm,gi,gr,clock⟩:=bisectionProgram_enclosure 2 (12*b+6) (by decide) r
    ((((2:ℝ)^b)⁻¹)^10) rp.le {a with pc:=0} rfl K (by simpa using exp) targ (by change 0<a.registers 13;rw [lowa];exact pos)
    (by change a.registers 13≤r;rw [lowa];exact below) (by change r≤a.registers 14;rw [higha];exact cap) (by positivity)
    (by change (a.registers 14-a.registers 13)/_≤_*a.registers 13;rw [show a.registers 14=4 from hi,show a.registers 13=r^2/4 from lo];exact grid)
  have tr:=execute_sequence bracketPrep bisectionProgram s a g 8 u ex halt eb
  have hclk:Nat.clog 2 (2+1)=2:=by decide
  rw [hclk] at clock
  refine ⟨_,_,tr,halted_sequence _ _ _ hb,by omega,rp.trans_le ur,ur,?_,gm.trans mem,?_,?_⟩
  · exact rel.trans (mul_le_mul_of_nonneg_left lr (by positivity))
  · intro i h;exact (gi i h).trans (idx i h)
  · intro i h;exact (gr i h).trans (regs i h)

def loadSquared:Program:=[.read 10 105 1,.halt]
def storedNormBracket:Program:=sequenceProgram loadSquared normBracket

/-- The pointer form loads the squared residual directly through natural
word 105. Word 104 holds b and real word 14 returns its upper norm estimate. -/
theorem stored_norm_bracket (s:MachineState) (b:ℕ) (r:ℝ) (start:s.pc=0) (bits:s.indices 104=b)
    (input:s.memory (s.indices 105)=r^2) (away:(4/5:ℝ)*((2:ℝ)^b)⁻¹≤r) (cap:r≤4):
    ∃ (t:ℕ) (f:MachineState),execute storedNormBracket t s=some f ∧ Halted storedNormBracket f ∧
      t≤552*b+292 ∧ 0<f.registers 14 ∧ r≤f.registers 14 ∧
      f.registers 14≤(1+(((2:ℝ)^b)⁻¹)^10)*r ∧ f.memory=s.memory ∧
      (∀ (i : ℕ), 103 ≤ i → f.indices i=s.indices i) ∧ (∀ (i : ℕ), 18 ≤ i → f.registers i=s.registers i):=by
  let a:MachineState:={s with pc:=1,registers:=Function.update s.registers 10 (s.memory (s.indices 105))}
  have load:execute loadSquared 1 s=some a:=by simp [loadSquared,execute,step,start,a]
  have stop:Halted loadSquared a:=rfl
  obtain ⟨t,f,run,hh,price,pos,lower,upper,mem,idx,regs⟩:=norm_bracket {a with pc:=0} b r rfl bits
    (by simpa only [a,Function.update_self] using input) away cap
  refine ⟨_,_,execute_sequence loadSquared normBracket s a f 1 t load stop run,halted_sequence _ _ _ hh,by omega,
    pos,lower,upper,mem,idx,?_⟩
  intro i hi
  exact (regs i hi).trans (by simp [a,Function.update_of_ne (by omega:i≠10)])
end NLARootMixedQR
end
