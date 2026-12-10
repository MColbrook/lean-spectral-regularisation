module

public import SpectralRegularisation.Implementation.RootTerminalFastNormSearchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalFastNorm
open DeterministicSpectralRegularisation NLARootTerminalNorm NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence

/-- Reuse the three Babylonian refinements in RootTerminalNormWork once fast
calibration has supplied the same upper and lower square bracket. -/
theorem triple_from_bracket (s : MachineState) (pc : s.pc=0) (pos : 0<s.registers 0)
    (dp : 0<s.registers 1) (lb : s.registers 0≤(s.registers 1)^2)
    (ub : (s.registers 1)^2≤4*s.registers 0) :
    ∃ f, execute triple 14 s=some f ∧ Halted triple f ∧
      Real.sqrt (s.registers 0)≤f.registers 1 ∧ f.registers 1≤(101/100)*Real.sqrt (s.registers 0) ∧
      NormFrame s f := by
  let a:=Real.sqrt (s.registers 0)
  let d:=s.registers 1
  have ap : 0<a:=Real.sqrt_pos.mpr pos
  have asq : a^2=s.registers 0:=Real.sq_sqrt pos.le
  have low : a≤d := (sq_le_sq₀ ap.le dp.le).mp (asq.trans_le lb)
  have high : d≤2*a := by
    apply (sq_le_sq₀ dp.le (by positivity)).mp
    rw [mul_pow,asq];norm_num;exact ub
  have acc:=three_estimates ap low high
  let r1:=stepped s
  let s2:={r1 with pc:=0}
  let r2:=stepped s2
  let s3:={r2 with pc:=0}
  let r3:=stepped s3
  have h1 : r1.registers 1=refineNorm (a^2) d := by simp [r1,stepped,d,asq]
  have h2 : r2.registers 1=refineNorm (a^2) (refineNorm (a^2) d) := by
    change refineNorm (r1.registers 0) (r1.registers 1)=_
    rw [h1];change refineNorm (s.registers 0) _=_;rw [asq]
  have h3 : r3.registers 1=refineNorm (a^2) (refineNorm (a^2) (refineNorm (a^2) d)) := by
    change refineNorm (r2.registers 0) (r2.registers 1)=_
    rw [h2];change refineNorm (s.registers 0) _=_;rw [asq]
  have first:=step_executes s pc dp
  have second:=step_executes s2 rfl (show 0<r1.registers 1 by rw [h1];exact ap.trans_le acc.1)
  have third:=step_executes s3 rfl (show 0<r2.registers 1 by rw [h2];exact ap.trans_le acc.2.1)
  have pair:=execute_sequence _ _ _ _ _ _ _ second.1 second.2 third.1
  have pairH:=halted_sequence stepProgram stepProgram _ third.2
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ first.1 first.2 pair,halted_sequence _ _ _ pairH,?_,?_,rfl,rfl,?_,?_⟩
  · change a≤r3.registers 1;rw [h3];exact acc.2.2.1
  · change r3.registers 1≤(101/100)*a;rw [h3];exact acc.2.2.2
  · rfl
  · intro i hi
    change r3.registers i=s.registers i
    simp [r3,s3,r2,s2,r1,stepped,Function.update_of_ne (by omega : i≠1),
      Function.update_of_ne (by omega : i≠2),Function.update_of_ne (by omega : i≠3)]

def fastProgram := sequenceProgram searchProgram triple

theorem fast_norm_correct (s : MachineState) (pc : s.pc=0) (b : ℕ) (pos : 0<s.registers 0)
    (hi : s.registers 0≤(4:ℝ)^b) (lo : 1≤(4:ℝ)^b*s.registers 0) :
    ∃ t f, execute fastProgram t s=some f ∧ Halted fastProgram f ∧
      t≤6*(Nat.clog 2 (b+1)+1)^2+25 ∧ Real.sqrt (s.registers 0)≤f.registers 1 ∧
      f.registers 1≤(101/100)*Real.sqrt (s.registers 0) ∧ NormFrame s f := by
  obtain ⟨q,v,run,halt,clock,dp,lb,ub,frame⟩:=search_correct s pc b pos hi lo
  let u:={v with pc:=0}
  have input : u.registers 0=s.registers 0:=frame.input
  obtain ⟨f,refineRun,refineH,lower,upper,frameR⟩:=triple_from_bracket u rfl (input ▸ pos) dp (input ▸ lb) (input ▸ ub)
  exact ⟨q+1+14,_,execute_sequence _ _ _ _ _ _ _ run halt refineRun,
    halted_sequence _ _ _ refineH,by omega,input ▸ lower,input ▸ upper,
    ⟨frameR.same_mem.trans frame.same_mem,frameR.same_indices.trans frame.same_indices,
     frameR.input.trans frame.input,fun i hi=>(frameR.same_real i hi).trans (frame.same_real i hi)⟩⟩

#print axioms fast_norm_correct
end NLARootTerminalFastNorm
end
