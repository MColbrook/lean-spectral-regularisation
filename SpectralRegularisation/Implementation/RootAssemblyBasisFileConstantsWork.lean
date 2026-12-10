module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileFromWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixIdentityWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixRepeatWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

def unitScalar:Program:=[.literal 8 1 1,.literal 9 0 2,.halt]
def unitState (s:MachineState):MachineState:={s with pc:=2,registers:=Function.update (Function.update s.registers 8 1) 9 0}

theorem ones_runs (n base:ℕ):
    Runs n base (sequenceProgram unitScalar (repeatAt (key 17))) (6*(n*n)+11)
      (fun M=>Function.update M 17 (fun _ _=>1)):=by
  intro s setup
  have hn:=setup.dimension
  subst n
  let g:=unitState s
  have start:execute unitScalar 2 {s with pc:=0}=some g:=by simp [g,unitScalar,unitState,execute,step]
  have halted:Halted unitScalar g:=rfl
  have ptr:g.indices (key 17)=slot base (s.indices 150082) 17:=setup.pointers _
  have one:(⟨g.registers 8,g.registers 9⟩:ℂ)=1:=by apply Complex.ext <;> simp [g,unitState]
  obtain ⟨f,ex,hf,value,frame,idx,reg⟩:=repeat_at (key 17) g (by decide)
  change readMatrix f.memory (g.indices (key 17)) (s.indices 150082)=(fun _ _=>⟨g.registers 8,g.registers 9⟩) at value
  rw [ptr,one] at value
  have fr:∀ z,z<slot base (s.indices 150082) 17 ∨ slot base (s.indices 150082) 17+2*(s.indices 150082*s.indices 150082)≤z → f.memory z=s.memory z:=by
    intro z h
    apply frame z
    change z<g.indices (key 17) ∨ g.indices (key 17)+2*(s.indices 150082*s.indices 150082)≤z
    rwa [ptr]
  obtain ⟨file,external⟩:=one_write s f 17 _ value fr
  have full:=execute_sequence _ _ {s with pc:=0} g f _ _ start halted ex
  refine ⟨_,_,full,halted_sequence _ _ _ hf,?_,file,external,fun i hi=>idx _ (by omega),?_⟩
  · change 2+1+(6*(s.indices 150082*s.indices 150082)+8)≤_
    omega
  · intro i hi
    have unchanged:g.registers i=s.registers i:=by simp [g,unitState,Function.update_of_ne (by omega : i≠8),Function.update_of_ne (by omega : i≠9)]
    exact (congrFun reg i).trans unchanged

theorem eye_runs (n base:ℕ):
    Runs n base (identityAt (key 18)) (6*(n*n)+4*n+36) (fun M=>Function.update M 18 1):=by
  intro s layout
  have hn:=layout.dimension
  subst n
  obtain ⟨t,f,ex,hf,time,value,frame,idx,reg⟩:=identity_at (key 18) s (by decide)
  simp only [layout.pointers] at value frame
  obtain ⟨file,external⟩:=one_write s f 18 _ value frame
  exact ⟨_,_,ex,hf,time,file,external,idx,fun i hi=>reg _ (by omega)⟩

end NLARootAssemblyBasisFile
end
