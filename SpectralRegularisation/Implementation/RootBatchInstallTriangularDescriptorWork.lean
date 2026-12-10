module

public import SpectralRegularisation.Implementation.RootBatchMeasuredTriangularBlockWork
public import SpectralRegularisation.Implementation.RootBatchOriginalThinNumeratorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

def nextColumn (p : Bool) : ℕ:=if p then 132812 else 132811
def nextBias (p : Bool) : ℕ:=if p then 132814 else 132813
def installRArgs : List Assignment := [.literal 132616 0,.literal 132617 1,.add 132700 132701 132616,.add 132701 132810 132616,
  .add 132711 132790 132616,.add 132712 132790 132617,.literal 132704 2,.add 132707 132811 132616,.add 132708 132812 132616,
  .add 132709 132813 132616,.add 132710 132814 132616,.literal 132752 0,.literal 132758 1]
def installRWords : Program := [.copy 132733 132817 1,.literal 132799 4 2,.halt]
def activeRWords (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 132733 (s.registers 132817)) 132799 4}
def installR := sequenceProgram (program installRArgs) installRWords
def installedR (a : MachineState) := relocateState (program installRArgs).length (activeRWords {run installRArgs a with pc:=0})

theorem install_r_execute (a : MachineState) (pc : a.pc=0) :
    execute installR 16 a=some (installedR a) ∧ Halted installR (installedR a) := by
  obtain ⟨ex,hh,_⟩:=program_correct installRArgs a pc
  let c:={run installRArgs a with pc:=0}
  have run : execute installRWords 2 c=some (activeRWords c):=by simp [execute,step,installRWords,activeRWords,c]
  have stop : Halted installRWords (activeRWords c):=rfl
  exact ⟨execute_sequence _ _ _ _ _ _ _ ex hh run,halted_sequence _ _ _ stop⟩

structure ResidentR (a : MachineState) (N b rows w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) : Prop where
  count : a.indices 132701=w
  height : a.indices 132810=rows
  bits : a.indices 132702=26*b
  mesh : a.registers 132730=groupMesh b
  limit : a.registers 132731=(groupMantissa b:ℝ)
  radix : a.registers 132732=((2^(26*b):ℕ):ℝ)
  place : a.registers 132817=((2^(26*b):ℕ):ℝ)^rows
  positive : 2≤N
  small : w≤N
  budget : (2*N)^4≤2^b
  bounds : ∀ p i,i<rows → ∀ j,j<w → |mat p i j|≤1
  cs : ∀ p,a.indices (nextColumn p)+w≤a.indices 31
  bs : ∀ p,a.indices (nextBias p)+rows≤a.indices 31
  data : ∀ p,Resident (26*b) rows w (groupMantissa b:ℤ) (fun i j=>meshInt (mat p i j) (groupMesh b))
    (a.indices (nextColumn p)) (a.indices (nextBias p)) a.memory

theorem installed_r_values (a : MachineState) :
    (installedR a).indices 132700=a.indices 132701 ∧ (installedR a).indices 132701=a.indices 132810 ∧
    (installedR a).indices 132711=a.indices 132790 ∧ (installedR a).indices 132712=a.indices 132790+1 ∧ (installedR a).indices 132704=2 ∧
    (installedR a).indices 132752=0 ∧ (installedR a).indices 132758=1 ∧
    (installedR a).indices 31=a.indices 31 ∧ (installedR a).memory=a.memory ∧
    (installedR a).registers 132799=4 := by
  simp [installedR,relocateState,activeRWords,installRArgs,run,applyAssignment,destination,value]

theorem installed_r_precision (a : MachineState) {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ} (r : ResidentR a N b rows w mat) :
    GroupPrecision (installedR a) N b rows w := by
  obtain ⟨wrd,hgt,_⟩:=installed_r_values a
  have p := r.positive
  refine ⟨wrd.trans r.count,hgt.trans r.height,?_,?_,?_,?_,?_,by omega,r.small,r.budget⟩
  all_goals simp [installedR,relocateState,activeRWords,installRArgs,run,applyAssignment,destination,value,r.bits,r.mesh,r.limit,r.radix,r.place]

theorem installed_r_input (a : MachineState) (j : ℕ) :
    splitInput (installedR a) j=complexWord a.memory (a.indices 132790+2*j) := by
  obtain ⟨_,_,base,imag,step,_,_,_,mem,_⟩:=installed_r_values a
  change (⟨rawComponent (installedR a) false j,rawComponent (installedR a) true j⟩:ℂ)=_
  rw [contiguous_split_input _ _ (by omega) step,base,mem]
  rfl

theorem install_r_scene (a : MachineState) {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (r : ResidentR a N b rows w mat) (span : a.indices 132790+2*w≤a.indices 31)
    (amp : ∀ j<w,‖complexWord a.memory (a.indices 132790+2*j)‖≤16*(N:ℝ)*groupScale b) :
    ComplexGroup (installedR a) N b rows w mat := by
  obtain ⟨_,_,base,imag,step,_,_,top,mem,_⟩:=installed_r_values a
  have col (p : Bool) : (installedR a).indices (columnPort p)=a.indices (nextColumn p):=by
    cases p <;> simp [installedR,relocateState,activeRWords,installRArgs,run,applyAssignment,destination,value,columnPort,nextColumn]
  have bias (p : Bool) : (installedR a).indices (biasPort p)=a.indices (nextBias p):=by
    cases p <;> simp [installedR,relocateState,activeRWords,installRArgs,run,applyAssignment,destination,value,biasPort,nextBias]
  refine ⟨installed_r_precision a r,r.bounds,?_,?_,?_,?_,?_⟩
  · intro p j hj;have h:=installed_r_input a j
    cases p
    · exact (Complex.abs_re_le_norm (splitInput (installedR a) j)).trans (h ▸ amp j hj)
    · exact (Complex.abs_im_le_norm (splitInput (installedR a) j)).trans (h ▸ amp j hj)
  · intro p j hj;cases p <;> simp [vectorPort,base,imag,step,top] <;> omega
  · intro p;rw [col,top];exact r.cs p
  · intro p;rw [bias,top];exact r.bs p
  · intro p;rw [col,bias,mem];exact r.data p
end NLARootBatch.Packed
end
