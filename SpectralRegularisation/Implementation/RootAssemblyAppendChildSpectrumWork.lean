module


public import SpectralRegularisation.Implementation.RootAssemblyChildValuesLoopWork
public import SpectralRegularisation.Implementation.RootAssemblySpectrumRetainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def prepareChild:=sequenceProgram (program childArgs) restoreZ
def appendChild:=sequenceProgram prepareChild appendCode
def childStart (s:MachineState):=restored (run childArgs {s with pc:=0})

theorem prepare_child (s:MachineState) :
    ∃ f,execute prepareChild 13 {s with pc:=0}=some f ∧ Halted prepareChild f ∧
        {f with pc:=0}={(childStart s) with pc:=0}:=by
  let g:=run childArgs {s with pc:=0}
  obtain ⟨ex,hg,_⟩:=program_correct childArgs {s with pc:=0} rfl
  obtain ⟨ef,hf⟩:=restore_shift g
  exact ⟨_,execute_sequence (program childArgs) restoreZ _ g _ _ _ ex hg ef,halted_sequence _ _ _ hf,rfl⟩

theorem append_child (s:MachineState)
    (room:s.indices 150100+2*(s.indices 114013*s.indices 114013)+2*s.indices 114013≤s.indices 63) :
    let d:=s.indices 114013
    let m:=s.indices 150082-d
    let a:=s.indices 63
    let v:=s.indices 150100+2*(d*d)
    let z:ℂ:=⟨s.registers 90,s.registers 91⟩
    ∃ f,execute appendChild (14*d+15) {s with pc:=0}=some f ∧ Halted appendChild f ∧
      (∀ j:Fin d,readComplex f.memory a (m+j.val)=2*readComplex s.memory v j.val+z) ∧
      (∀ j,j<a+2*m ∨ a+2*(m+d)≤j → f.memory j=s.memory j) ∧
      (∀ j,111≤j → f.indices j=s.indices j) ∧ f.registers 8=s.registers 90 ∧ f.registers 13=s.registers 91:=by
  intro d m a v z
  let g:=childStart s
  obtain ⟨p,ep,hp,peq⟩:=prepare_child s
  obtain ⟨src,dst,zero,bound,one,high⟩:=child_args s
  have xx:g.indices 40=v:=src
  have yy:g.indices 41=a+2*m:=dst
  have dd:g.indices 43=d:=bound
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:(run childArgs {s with pc:=0}).registers=s.registers:=run_reals _ _
  have re:g.registers 8=s.registers 90:=by simp [g,childStart,restored,gr]
  have im:g.registers 13=s.registers 91:=by simp [g,childStart,restored,gr]
  obtain ⟨f,ef,hf,data,frame,ix,reg⟩:=append_values g zero one (by rw [xx,dd,yy];dsimp [v,a,d] at *;omega)
  have both:=execute_sequence prepareChild appendCode {s with pc:=0} p f _ _ ep hp (peq ▸ ef)
  refine ⟨_,?_,halted_sequence _ _ _ hf,?_,?_,?_,(reg 8 (by decide)).trans re,(reg 13 (by decide)).trans im⟩
  · rw [dd] at both
    exact (show 13+1+(14*d+1)=14*d+15 by omega) ▸ both
  · intro j
    have rr:=data j (by rw [dd];exact j.isLt) 0 (by decide)
    have ii:=data j (by rw [dd];exact j.isLt) 1 (by decide)
    simp [xx,yy,re,im,gm] at rr ii
    change readComplex f.memory a (m+j.val)=_
    apply Complex.ext
    · simpa [readComplex,z,Nat.mul_add,Nat.add_assoc] using rr
    · simpa [readComplex,z,Nat.mul_add,Nat.add_assoc] using ii
  · intro j hj
    change f.memory j=s.memory j
    rw [←gm]
    exact frame j (by rw [yy,dd];omega)
  · intro j hj;exact (ix j (by omega)).trans (high j hj)

end NLARootAssemblySpectrumWrite
end
