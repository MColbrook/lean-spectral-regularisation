module


public import SpectralRegularisation.Implementation.RootAssemblyTrailingWriteArgsWork
public import SpectralRegularisation.Implementation.RootAssemblyDiagonalShiftLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyShiftWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARealWeightedBlockAxpy

def configured := sequenceProgram (program args) save
def scaled := sequenceProgram configured blockAxpyProgram
def shiftReady := sequenceProgram scaled restore
def writeTrailing := sequenceProgram shiftReady diagonalShift

/-- Raw-word description at the end of the AXPY, with the original
complex shift restored for the diagonal pass. -/
structure Scaled (s f:MachineState) (n d dest:ℕ) : Prop where
  addr : f.indices 111=dest
  dim : f.indices 114=d
  stride : f.indices 115=2*(n+1)
  realShift : f.registers 8=s.registers 8
  imagShift : f.registers 13=s.registers 13
  words : ∀ r,r<d → ∀ j,j<2*d → f.memory (dest+2*n*r+j)=
    s.memory (dest+2*n*r+j)+2*s.memory (s.indices 150100+2*d*r+j)
  frame : ∀ a,(∀ r,r<d → a<dest+2*n*r ∨ dest+2*n*r+2*d≤a) → f.memory a=s.memory a

theorem scale_ready (s:MachineState) (n d:ℕ) (nn:s.indices 150082=n) (dn:s.indices 114013=d)
    (le:d≤n) (sep:startWord n d (s.indices 91065)+2*n*d≤s.indices 150100) :
    let dest:=startWord n d (s.indices 91065)
    ∃ t f,execute shiftReady t {s with pc:=0}=some f ∧ Halted shiftReady f ∧ t≤18*d*d+5*d+31 ∧ Scaled s f n d dest := by
  intro dest
  let g:=run args {s with pc:=0}
  obtain ⟨de,ne,src,ds,ad,dd,st⟩:=args_ready s
  simp only [nn,dn] at de ne ds ad dd st
  have gi:=program_correct args {s with pc:=0} rfl
  have mem:g.memory=s.memory:=run_memory args {s with pc:=0}
  have regs:g.registers=s.registers:=run_reals args {s with pc:=0}
  have eh:=save_ok g
  let ready:=relocateState (program args).length (saved g)
  have ex:=execute_sequence (program args) save {s with pc:=0} g _ args.length 2 gi.1 gi.2.1 eh.1
  have hh:Halted configured ready:=halted_sequence _ _ _ eh.2
  obtain ⟨u,out,eu,hu,_,clock,words,frame,_,_,_,_,high,real⟩:=
    blockAxpyProgram_correct d n (s.indices 150100) dest {ready with pc:=0} le (Or.inr sep) rfl de ne src ds
  have ep:=execute_sequence configured blockAxpyProgram {s with pc:=0} ready out _ _ ex hh eu
  let a:=relocateState configured.length out
  have hpa:Halted scaled a:=halted_sequence _ _ _ hu
  have back:=restore_ok a
  let finish:=relocateState scaled.length (unsaved a)
  have both:=execute_sequence scaled restore {s with pc:=0} a _ _ _ ep hpa back.1
  refine ⟨_,finish,both,halted_sequence _ _ _ back.2,?_,?_⟩
  · change args.length+1+2+1+u+1+1≤18*d*d+5*d+31
    have sz:args.length=15:=rfl
    omega
  · refine ⟨(high 111 (by decide)).trans ad,(high 114 (by decide)).trans dd,(high 115 (by decide)).trans st,?_,?_,?_,?_⟩
    · change (Function.update a.registers 8 (a.registers 140)) 8=s.registers 8
      rw [Function.update_self]
      change out.registers 140=_
      rw [real 140 (by decide)]
      simp [ready,saved,relocateState,regs]
    · change (Function.update a.registers 8 (a.registers 140)) 13=s.registers 13
      rw [Function.update_of_ne (by decide : (13:ℕ)≠8)]
      change out.registers 13=_
      rw [real 13 (by decide)]
      simp [ready,saved,relocateState,regs]
    · intro r hr j hj
      change out.memory _=_
      simpa only [ready,relocateState,saved,Function.update_self,mem] using words r hr j hj
    · intro j hj
      exact (frame j hj).trans (congrFun mem j)

end NLARootAssemblyShiftWrite
end
