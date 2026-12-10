module

public import SpectralRegularisation.Implementation.RootBatchGroupReadTransportWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredFinalBasisWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient

def selectBasisVector : List Assignment:=[.literal 132699 0,.add 132711 132797 132699,.literal 132699 1,
  .add 132712 132797 132699,.literal 132704 2]
def basisGain : Program:=[.literal 132799 1 1,.halt]
def readyBasis (a : MachineState) : MachineState :=
  {run selectBasisVector a with pc:=1,registers:=Function.update a.registers 132799 1}
def prepareBasis :=sequenceProgram (program selectBasisVector) basisGain
def activeBasis (a : MachineState) :=relocateState (program selectBasisVector).length (readyBasis a)

theorem prepare_basis_vector (a : MachineState) (pc : a.pc=0) :
    execute prepareBasis 7 a=some (activeBasis a) ∧ Halted prepareBasis (activeBasis a) :=by
  obtain ⟨p,h,_⟩:=program_correct selectBasisVector a pc
  let c:={run selectBasisVector a with pc:=0}
  have go : execute basisGain 1 c=some (readyBasis a):=by
    simp [execute,step,basisGain,readyBasis,c,run_reals]
  have halt : Halted basisGain (readyBasis a):=rfl
  exact ⟨execute_sequence _ _ _ _ _ _ _ p h go,halted_sequence _ _ _ halt⟩

theorem active_basis_indices (a : MachineState) (k : ℕ) (h : k≠132699) (h1 : k≠132711) (h2 : k≠132712) (h3 : k≠132704) :
    (activeBasis a).indices k=a.indices k :=by
  simp [activeBasis,readyBasis,relocateState,selectBasisVector,run,applyAssignment,destination,value,
    Function.update_of_ne h,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]

theorem active_basis_word (a : MachineState) (i : ℕ) :
    splitInput (activeBasis a) i=complexWord a.memory (a.indices 132797+2*i):=by
  have reim : (activeBasis a).indices 132712=(activeBasis a).indices 132711+1 ∧
      (activeBasis a).indices 132704=2 ∧ (activeBasis a).indices 132711=a.indices 132797:=by
    simp [activeBasis,readyBasis,relocateState,selectBasisVector,run,applyAssignment,destination,value]
  change (⟨rawComponent (activeBasis a) false i,rawComponent (activeBasis a) true i⟩:ℂ)=_
  rw [contiguous_split_input _ _ reim.1 reim.2.1,reim.2.2]
  have mem : (activeBasis a).memory=a.memory:=run_memory _ _
  rw [mem];rfl

theorem active_basis_scene (a : MachineState) {N b : ℕ} {mat : Bool→ℕ→ℕ→ℝ} (p : PendingThin a N b N N mat)
    (room : a.indices 132797+2*N≤a.indices 31)
    (amp : ∀ i<N,‖complexWord a.memory (a.indices 132797+2*i)‖≤16*(N:ℝ)*groupScale b) :
    ComplexGroup (activeBasis a) N b N N mat :=by
  have normport (k : ℕ) (hk : k≠132799) : (activeBasis a).registers k=a.registers k:=by
    simp [activeBasis,readyBasis,relocateState,Function.update_of_ne hk]
  have top : (activeBasis a).indices 31=a.indices 31:=active_basis_indices _ _ (by decide) (by decide) (by decide) (by decide)
  have cp (z : Bool) : (activeBasis a).indices (columnPort z)=a.indices (columnPort z):=by
    apply active_basis_indices <;> cases z <;> decide
  have bp (z : Bool) : (activeBasis a).indices (biasPort z)=a.indices (biasPort z):=by
    apply active_basis_indices <;> cases z <;> decide
  have mem : (activeBasis a).memory=a.memory:=run_memory _ _
  have pp : GroupPrecision (activeBasis a) N b N N:=
    ⟨(active_basis_indices a 132700 (by decide) (by decide) (by decide) (by decide)).trans p.parameters.count,
    (active_basis_indices a 132701 (by decide) (by decide) (by decide) (by decide)).trans p.parameters.height,
    (active_basis_indices a 132702 (by decide) (by decide) (by decide) (by decide)).trans p.parameters.bits,
    (normport _ (by decide)).trans p.parameters.mesh,(normport _ (by decide)).trans p.parameters.limit,
    (normport _ (by decide)).trans p.parameters.radix,(normport _ (by decide)).trans p.parameters.place,
    p.parameters.positive,p.parameters.small,p.parameters.budget⟩
  refine ⟨pp,p.entries,?_,?_,?_,?_,?_⟩
  · intro z i hi;have nw:=active_basis_word a i
    have cap : ‖splitInput (activeBasis a) i‖≤16*(N:ℝ)*groupScale b:=nw ▸ amp i hi
    cases z
    · exact (Complex.abs_re_le_norm _).trans cap
    · exact (Complex.abs_im_le_norm _).trans cap
  · intro z i hi;cases z <;> simp [activeBasis,readyBasis,relocateState,selectBasisVector,vectorPort,run,applyAssignment,destination,value] <;> omega
  · intro z;rw [cp,top];exact p.cs z
  · intro z;rw [bp,top];exact p.bs z
  · intro z;rw [cp,bp,mem];exact p.resident z
end NLARootBatch.Packed
end
