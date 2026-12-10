module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseCopySetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

def copyFactorColumn (tri:Bool):Program:=sequenceProgram (bankCopySetup tri) copyWordsProgram

theorem copy_factor_column (tri:Bool) (s:MachineState) (pc:s.pc=0)
    (apart:targetColumn tri s+2*copyCount tri s≤s.indices (stagingPointer tri)):
    ∃ (t:ℕ) (f:MachineState),execute (copyFactorColumn tri) t s=some f ∧ Halted (copyFactorColumn tri) f ∧
      t≤12*copyCount tri s+15 ∧
      (∀ i:ℕ,i<2*copyCount tri s → f.memory (targetColumn tri s+i)=s.memory (s.indices (stagingPointer tri)+i)) ∧
      (∀ a:ℕ,a<targetColumn tri s ∨ targetColumn tri s+2*copyCount tri s≤a → f.memory a=s.memory a) ∧
      f.indices 31=s.indices 31 ∧ (∀ (i : ℕ), 95 ≤ i → f.indices i=s.indices i) ∧
      (∀ (i : ℕ), 9 ≤ i → f.registers i=s.registers i):=by
  obtain ⟨a,set,stop,count,src,dst,mem,reg,front,keep⟩:=bank_copy_setup tri s pc
  obtain ⟨t,f,copy,halt,words,out,_,idx,price⟩:=copyWordsProgram_correct (2*copyCount tri s) (s.indices (stagingPointer tri))
    (targetColumn tri s) {a with pc:=0} rfl count src dst (Or.inl apart)
  have rf:=execute_keeps_large_reals copyWordsProgram 9 t {a with pc:=0} f (by rfl) copy
  exact ⟨_,_,execute_sequence _ _ s a f 8 t set stop copy,halted_sequence _ _ _ halt,by omega,
    fun i hi=>(words i hi).trans (congrFun mem _),fun z hz=>(out z hz).trans (congrFun mem _),
    (idx 31 (by decide)).trans front,fun i hi=>(idx i (by omega)).trans (keep i hi),
    fun i hi=>(rf i hi).trans (congrFun reg i)⟩
end NLARootMixedQR
end
