module

public import SpectralRegularisation.Implementation.RootAssemblyQRResidualAccumulatorWork
public import SpectralRegularisation.Implementation.RootAssemblyQRResidualWordNormWork
public import SpectralRegularisation.Implementation.RootAssemblyQRStoredNormBracketWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def packedNormBracket:Program:=sequenceProgram packedEnergyProgram normBracket

/-- The input consists only of contiguous complex coordinates and the three
integer parameters. The same execution reads the actual packed column and
computes its positive upper norm. Every memory cell is preserved. -/
theorem packed_norm_bracket {n:ℕ} (s:MachineState) (b:ℕ) (x:EuclideanSpace ℂ (Fin n))
    (start:s.pc=0) (bits:s.indices 104=b) (dimension:s.indices 106=n)
    (hre:∀ i:Fin n,s.memory (s.indices 105+2*i.val)=(x i).re)
    (him:∀ i:Fin n,s.memory (s.indices 105+2*i.val+1)=(x i).im)
    (away:(4/5:ℝ)*((2:ℝ)^b)⁻¹≤‖x‖) (cap:‖x‖≤4):
    ∃ (t:ℕ) (f:MachineState),execute packedNormBracket t s=some f ∧ Halted packedNormBracket f ∧
      t≤10*n+552*b+298 ∧ 0<f.registers 14 ∧ ‖x‖≤f.registers 14 ∧
      f.registers 14≤(1+(((2:ℝ)^b)⁻¹)^10)*‖x‖ ∧ f.memory=s.memory ∧
      (∀ (i : ℕ), 103 ≤ i → f.indices i=s.indices i) ∧ (∀ (i : ℕ), 18 ≤ i → f.registers i=s.registers i):=by
  obtain ⟨a,acc,stop,total,mem,idx,reg⟩:=packed_energy s start
  rw [dimension,word_energy_eq_squared_norm s.memory (s.indices 105) x hre him] at total
  obtain ⟨u,f,run,halt,clock,pos,lower,upperBound,fmem,fidx,freg⟩:=norm_bracket {a with pc:=0} b ‖x‖
    rfl ((idx 104 (by decide)).trans bits) total away cap
  refine ⟨_,_,execute_sequence packedEnergyProgram normBracket s a f (10*s.indices 106+7) u acc stop run,
    halted_sequence _ _ _ halt,by omega,pos,lower,upperBound,fmem.trans mem,?_,?_⟩
  · intro i hi; exact (fidx i hi).trans (idx i hi)
  · intro i hi; exact (freg i hi).trans (reg i hi)
end NLARootMixedQR
end
