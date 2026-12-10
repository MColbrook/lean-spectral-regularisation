module

public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open NLARootBatch.Packed

def integerPlaneSetup (imag : Bool) : List Assignment := [
  .literal 185225 0,.add 131040 185202 185225,.add 131041 185203 185225,
  .add 131042 185204 185225,.literal 131045 0,
  .add 131043 31 185225,.add 131044 131043 185202,.add 31 131044 185203,
  .add (planeBias imag) 131043 185225,.add (planeColumn imag) 131044 185225]
def integerPlaneWords : Program := [.copy 131042 187465 1,.copy 131041 187466 2,.halt]
def afterIntegerPlaneWords (a : MachineState) : MachineState :=
  {a with pc:=2,registers:=(Function.update (Function.update a.registers 131042 (a.registers 187465))
    131041 (a.registers 187466))}
def integerPlaneHeader (imag : Bool) := sequenceProgram (program (integerPlaneSetup imag)) integerPlaneWords
def integerPlaneReady (a : MachineState) (imag : Bool) :=
  relocateState (program (integerPlaneSetup imag)).length
    (afterIntegerPlaneWords {run (integerPlaneSetup imag) a with pc:=0})
def integerPlaneProgram (imag : Bool) := sequenceProgram (integerPlaneHeader imag) Prepare.prepare

theorem integer_plane_header (a : MachineState) (pc : a.pc=0) (imag : Bool) :
    execute (integerPlaneHeader imag) 13 a=some (integerPlaneReady a imag) ∧
    Halted (integerPlaneHeader imag) (integerPlaneReady a imag) := by
  obtain ⟨ex,hh,_⟩ := program_correct (integerPlaneSetup imag) a pc
  let c := {run (integerPlaneSetup imag) a with pc:=0}
  have ew : execute integerPlaneWords 2 c=some (afterIntegerPlaneWords c) := by
    simp [execute,step,integerPlaneWords,afterIntegerPlaneWords,c]
  have hw : Halted integerPlaneWords (afterIntegerPlaneWords c) := rfl
  exact ⟨execute_sequence _ _ _ _ _ _ _ ex hh ew,halted_sequence _ _ _ hw⟩

/-- An already rounded integer plane is packed in linear rectangle time.
No per-entry quantization or precision-length loop is used here. -/
theorem prepare_integer_plane (a : MachineState) (pc : a.pc=0) (imag : Bool)
    (bits rows w : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ)
    (height : a.indices 185202=rows) (width : a.indices 185203=w)
    (shift : a.registers 187465=(H:ℝ)) (radix : a.registers 187466=((2^bits:ℕ):ℝ))
    (span : a.indices 185204+rows*w≤a.indices 31)
    (input : ∀ i<rows,∀ j<w,a.memory (a.indices 185204+(i*w+j))=(M i j:ℝ)) :
    ∃ t f,execute (integerPlaneProgram imag) t a=some f ∧ Halted (integerPlaneProgram imag) f ∧
      t≤4*rows+w*(15*rows+12)+40 ∧
      f.indices (planeBias imag)=a.indices 31 ∧ f.indices (planeColumn imag)=a.indices 31+rows ∧
      f.indices 31=a.indices 31+rows+w ∧
      Resident bits rows w H M (f.indices (planeColumn imag)) (f.indices (planeBias imag)) f.memory ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ k,132700≤k → k≠185225 → k≠planeBias imag → k≠planeColumn imag → f.indices k=a.indices k) ∧
      (∀ k,132700≤k → f.registers k=a.registers k) := by
  obtain ⟨header,headerHalt⟩ := integer_plane_header a pc imag
  let c := {integerPlaneReady a imag with pc:=0}
  have cfg : c.indices 131045=0 ∧ c.indices 131040=rows ∧ c.indices 131041=w ∧
      c.indices 131042=a.indices 185204 ∧ c.indices 131043=a.indices 31 ∧
      c.indices 131044=a.indices 31+rows ∧ c.registers 131042=(H:ℝ) ∧
      c.registers 131041=((2^bits:ℕ):ℝ) ∧ c.memory=a.memory ∧
      c.indices (planeBias imag)=a.indices 31 ∧ c.indices (planeColumn imag)=a.indices 31+rows ∧
      c.indices 31=a.indices 31+rows+w := by
    cases imag <;> simp [c,integerPlaneReady,relocateState,afterIntegerPlaneWords,integerPlaneSetup,
      planeBias,planeColumn,run,applyAssignment,destination,value,height,width,shift,radix]
  rcases cfg with ⟨first,rh,nw,src,bias,cols,hh,rd,mem,pb,pc',front⟩
  obtain ⟨u,g,ex,halt,cost,columns,biases,frame⟩ := Prepare.prepared c rfl bits rows w H M first rh nw hh rd
    (by intro i hi j hj;simpa only [Prepare.word,src,nw,mem] using input i hi j hj)
    (by rw [src,bias];exact span) (by rw [bias,cols])
  let f := relocateState (integerPlaneHeader imag).length g
  have keep (k : ℕ) (hk : 132700≤k) : g.indices k=c.indices k ∧ g.registers k=c.registers k :=
    Prepare.protected_words ex k (by omega) (Or.inr (by omega))
  have pib : f.indices (planeBias imag)=a.indices 31 := by
    exact (keep _ (by cases imag <;> decide)).1.trans pb
  have pic : f.indices (planeColumn imag)=a.indices 31+rows := by
    exact (keep _ (by cases imag <;> decide)).1.trans pc'
  have pf : f.indices 31=a.indices 31+rows+w :=
    (Prepare.protected_words ex 31 (by decide) (Or.inl (by decide))).1.trans front
  refine ⟨13+1+u,f,execute_sequence _ _ _ _ _ _ _ header headerHalt ex,
    halted_sequence _ _ _ halt,by omega,pib,pic,pf,?_,?_,?_,?_⟩
  · rw [pib,pic]
    constructor
    · intro j hj;simpa only [f,relocateState,cols] using columns j hj
    · intro i hi;simpa only [f,relocateState,bias] using biases i hi
  · intro x hx
    exact (frame x (Or.inl (by rw [bias];omega)) (Or.inl (by rw [cols];omega))).trans (congrFun mem x)
  · intro k hk hz hb hc
    rw [show f.indices k=c.indices k from (keep k hk).1]
    change (run (integerPlaneSetup imag) a).indices k=a.indices k
    apply run_index_outside
    intro instruction member equal
    simp only [integerPlaneSetup,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst instruction <;>
      simp only [destination] at equal <;> omega
  · intro k hk
    rw [show f.registers k=c.registers k from (keep k hk).2]
    change (afterIntegerPlaneWords {run (integerPlaneSetup imag) a with pc:=0}).registers k=a.registers k
    simp only [afterIntegerPlaneWords,Function.update_of_ne (show k≠131042 by omega),
      Function.update_of_ne (show k≠131041 by omega)]
    exact congrFun (run_reals (integerPlaneSetup imag) a) k

#print axioms integer_plane_header
#print axioms prepare_integer_plane
end NLARootBatch.MomentConstruction
end
