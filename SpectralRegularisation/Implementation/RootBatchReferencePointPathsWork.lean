module

public import SpectralRegularisation.Implementation.RootBatchReferenceFramedAxisPathWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def imaginaryAxisArgs:Program:=[.literal 190321 0 1,.add 190300 190320 190321 2,.halt]
def imaginaryAxisReady (a:MachineState):MachineState:=
  {a with pc:=2,registers:=Function.update (Function.update a.registers 190321 0) 190300 (a.registers 190320)}

theorem imaginary_axis_args (a:MachineState) (pc:a.pc=0):
    execute imaginaryAxisArgs 2 a=some (imaginaryAxisReady a) ∧ Halted imaginaryAxisArgs (imaginaryAxisReady a):=by
  constructor
  · simp [execute,step,imaginaryAxisArgs,imaginaryAxisReady,pc,Function.update_apply]
  · rfl

def pointPathProgram:=sequenceProgram (sequenceProgram buildAxisPath imaginaryAxisArgs) buildAxisPath

/-- The program reads two real coordinates and the common integer depth. It
allocates and writes the two arrays of integer keys into one physical memory. -/
theorem generate_point_paths (a:MachineState) (pc:a.pc=0) (z:ℂ) (T:ℕ) (rad:‖z‖≤2)
    (zr:a.registers 190300=z.re) (zi:a.registers 190320=z.im) (depth:a.indices 190302=T):
    ∃ t f,execute pointPathProgram t a=some f ∧ Halted pointPathProgram f ∧ t≤28*(T+1)+28 ∧
      f.indices 31=a.indices 31+2*(T+1) ∧
      (∀ j,j≤T → f.memory (a.indices 31+j)=(((sourceKey (cellWidth j) z).1:ℤ):ℝ) ∧
        f.memory (a.indices 31+(T+1)+j)=(((sourceKey (cellWidth j) z).2:ℤ):ℝ)) ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+2*(T+1)≤y → f.memory y=a.memory y) ∧
      (∀ k,k∉axisUsed → f.indices k=a.indices k) ∧
      ∀ k,k<190300 ∨ 190321<k → f.registers k=a.registers k:=by
  obtain ⟨u,b,ex,hx,ux,px,mx,bf,bix,br⟩:=generate_axis_path_framed a pc z.re T ((Complex.abs_re_le_norm z).trans rad) zr depth
  let bb:={b with pc:=0}
  obtain ⟨args,ha⟩:=imaginary_axis_args bb rfl
  let into:=relocateState buildAxisPath.length (imaginaryAxisReady bb)
  let c:={into with pc:=0}
  have priorRun:=execute_sequence _ _ _ _ _ _ _ ex hx args
  have ch:c.indices 31=a.indices 31+(T+1):=bf
  have ci:c.registers 190300=z.im:=by
    change Function.update (Function.update b.registers 190321 0) 190300 (b.registers 190320) 190300=_
    rw [Function.update_self];exact (br _ (by decide)).trans zi
  have ct:c.indices 190302=T:=(bix _ (by decide)).trans depth
  obtain ⟨v,f,run,stop,vc,py,my,ff,ix,rr⟩:=generate_axis_path_framed c rfl z.im T ((Complex.abs_im_le_norm z).trans rad) ci ct
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ priorRun (halted_sequence _ _ _ ha) run,halted_sequence _ _ _ stop,?_,?_,?_,?_,?_,?_⟩
  · omega
  · change f.indices 31=_;rw [ff,ch];omega
  · intro j hj
    constructor
    · change f.memory (a.indices 31+j)=_
      rw [my _ (Or.inl (by rw [ch];omega))];exact px j hj
    · change f.memory (a.indices 31+(T+1)+j)=_
      rw [←ch];exact py j hj
  · intro y out;change f.memory y=_
    rw [my y (by rw [ch];omega)]
    exact mx y (by omega)
  · intro k hk;exact (ix k hk).trans (bix k hk)
  · intro k hk
    change f.registers k=_
    rw [rr k (by omega)]
    change Function.update (Function.update b.registers 190321 0) 190300 (b.registers 190320) k=_
    rw [Function.update_of_ne (show k≠190300 by omega),Function.update_of_ne (show k≠190321 by omega)]
    exact br k (by omega)

end NLARootBatch.MomentGeometry
end
