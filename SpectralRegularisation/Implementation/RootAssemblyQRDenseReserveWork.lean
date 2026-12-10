module

public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def denseReserveArgs:Program:=[.indexLiteral 94 0 1,.indexLiteral 178101 0 2,.indexAdd 178110 31 94 3,
  .indexMul 0 178100 178100 4,.indexAdd 0 0 0 5,.indexAdd 178111 31 0 6,.indexAdd 16 178111 94 7,.indexAdd 31 178111 0 8,.halt]

def reserved (s:MachineState):MachineState:=
  let size:=denseSize (s.indices 178100)
  let F:=s.indices 31
  {s with
    pc := 8
    indices :=Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 94 0) 178101 0) 178110 F) 0 size)
      178111 (F+size)) 16 (F+size)) 31 (F+size+size)}

def reserveDenseFactors:Program:=sequenceProgram denseReserveArgs NLAZeroWordArray.zeroProgram

theorem reserve_arguments (s:MachineState) (pc:s.pc=0):
    execute denseReserveArgs 8 s=some (reserved s) ∧ Halted denseReserveArgs (reserved s):=by
  exact ⟨by simp [reserved,denseReserveArgs,denseSize,execute,step,pc,two_mul,Function.update_idem],rfl⟩

theorem reserve_dense_factors (s:MachineState) (n:ℕ) (pc:s.pc=0) (dim:s.indices 178100=n):
    ∃ (t:ℕ) (f:MachineState),execute reserveDenseFactors t s=some f ∧ Halted reserveDenseFactors f ∧
      t≤8*(n*n)+14 ∧ f.indices 178110=s.indices 31 ∧ f.indices 178111=s.indices 31+denseSize n ∧
      f.indices 31=s.indices 31+denseSize n+denseSize n ∧ f.indices 178101=0 ∧
      (∀ j:ℕ,j<denseSize n → f.memory (s.indices 31+denseSize n+j)=0) ∧
      (∀ a:ℕ,a<s.indices 31+denseSize n ∨ f.indices 31≤a → f.memory a=s.memory a) ∧
      (∀ (i : ℕ), 95 ≤ i → i≠178101 → i≠178110 → i≠178111 → f.indices i=s.indices i) ∧
      (∀ (i : ℕ), 1 ≤ i → f.registers i=s.registers i):=by
  let a:=reserved s
  obtain ⟨before,stop⟩:=reserve_arguments s pc
  have h0:a.indices 0=denseSize n:=by simp [a,reserved,dim]
  have h16:a.indices 16=s.indices 31+denseSize n:=by simp [a,reserved,dim]
  obtain ⟨t,f,run,halt,_,words,frame,_,idx,regs,price⟩:=NLAZeroWordArray.zeroProgram_correct (denseSize n)
    (s.indices 31+denseSize n) {a with pc:=0} rfl h0 h16
  have clock:t≤8*(n*n)+5:=by unfold denseSize at price;omega
  have front:f.indices 31=s.indices 31+denseSize n+denseSize n:=(idx 31 (by decide)).trans (by simp [a,reserved,dim])
  refine ⟨_,_,execute_sequence _ _ s a f 8 t before stop run,halted_sequence _ _ _ halt,by omega,
    (idx 178110 (by decide)).trans (by simp [a,reserved]),(idx 178111 (by decide)).trans (by simp [a,reserved,dim]),
    front,(idx 178101 (by decide)).trans (by simp [a,reserved]),words,?_,?_,regs⟩
  · intro x hx
    change x<s.indices 31+denseSize n ∨ f.indices 31≤x at hx
    rw [front] at hx
    exact frame x hx
  · intro i hi i₁ i₂ i₃
    exact (idx i (by omega)).trans (by simp [a,reserved,Function.update_of_ne i₁,Function.update_of_ne i₂,
      Function.update_of_ne i₃,Function.update_of_ne (by omega:i≠0),Function.update_of_ne (by omega:i≠16),
      Function.update_of_ne (by omega:i≠31),Function.update_of_ne (by omega:i≠94)])
end NLARootMixedQR
end
