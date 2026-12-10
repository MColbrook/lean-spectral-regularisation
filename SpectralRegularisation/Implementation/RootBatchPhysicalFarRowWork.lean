module

public import SpectralRegularisation.Implementation.RootBatchMeasuredFarComponentWork
public import SpectralRegularisation.Implementation.RootBatchDyadicGroupPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANodewiseQuotient

/-- The four contiguous real output blocks immediately precede index 31.
Each block also contains the preceding w-word quantized input. -/
def farRowArgs : List Assignment := [
  .literal 132654 0,.literal 132655 4,.literal 132656 2,
  .add 132657 132700 132701,.mul 132658 132655 132657,.sub 132659 31 132658,
  .add 132660 132659 132700,.add 131610 132660 132752,
  .add 131611 131610 132657,.add 131612 131611 132657,.add 131613 131612 132657,
  .add 15 31 132654,.add 16 132750 132654,.mul 132661 132656 132752,
  .add 17 132751 132661,.add 132662 31 132656,.add 18 132662 132661]

def farRowBase (s : MachineState) := s.indices 31-4*(s.indices 132700+s.indices 132701)
def farProductAddr (s : MachineState) (k : ℕ) :=
  farRowBase s+s.indices 132700+s.indices 132752+k*(s.indices 132700+s.indices 132701)
def poleRowAddr (s : MachineState) := s.indices 132751+2*s.indices 132752
def farOutputAddr (s : MachineState) := s.indices 31+2+2*s.indices 132752

structure FarRowConfig (s c : MachineState) : Prop where
  first : ∀ k : Fin 4,c.indices (131610+k.val)=farProductAddr s k.val
  temp : c.indices 15=s.indices 31
  node : c.indices 16=s.indices 132750
  pole : c.indices 17=poleRowAddr s
  out : c.indices 18=farOutputAddr s
  memory : c.memory=s.memory

theorem far_row_config (s : MachineState) : FarRowConfig s (run farRowArgs s) := by
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · intro k;fin_cases k <;> simp [farRowArgs,run,applyAssignment,destination,value,farProductAddr,farRowBase] <;> ring
  all_goals simp [farRowArgs,run,applyAssignment,destination,value,poleRowAddr,farOutputAddr]

def routedFarRow := NLABalancedRecoveryStageSequence.sequenceProgram (program farRowArgs) measuredOffPoleCell

theorem far_row_compute (s : MachineState) (pc : s.pc=0) (z pole : ℂ)
    (zw : complexWord s.memory (s.indices 132750)=z) (pw : complexWord s.memory (poleRowAddr s)=pole)
    (zs : s.indices 132750+2≤s.indices 31) (ps : poleRowAddr s+2≤s.indices 31) (nz : z≠pole)
    (N T : ℝ) (n2 : 2≤N) (budget : (2*N)^4≤T) (far : ‖z-pole‖⁻¹≤4*T) (A B C D : ℝ)
    (rows : ∀ k : Fin 4, |s.memory (farProductAddr s k.val)-(![A,B,C,D] : Fin 4→ℝ) k|≤
      N*((T⁻¹)^8*(16*N*T)+2*(T⁻¹)^8)) :
    ∃ f,execute routedFarRow 55 s=some f ∧ Halted routedFarRow f ∧
      ‖complexWord f.memory (farOutputAddr s)-((((A-B:ℝ):ℂ)+((C+D:ℝ):ℂ)*Complex.I)/(z-pole))‖≤1/(1000000*N^4) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) := by
  obtain ⟨runA,hA,_⟩:=program_correct farRowArgs s pc
  let c:={run farRowArgs s with pc:=0}
  have h0:=far_row_config s
  have h : FarRowConfig s c:=⟨h0.first,h0.temp,h0.node,h0.pole,h0.out,h0.memory⟩
  have read4 (k : Fin 4) : fourWord c k.val=s.memory (farProductAddr s k.val):=by
    unfold fourWord;rw [h.first,h.memory]
  obtain ⟨f,ex,hh,val,frame⟩:=measured_far_component c rfl z pole
    (by rw [h.node,h.memory];exact zw) (by rw [h.pole,h.memory];exact pw)
    (by rw [h.node,h.temp];exact zs) (by rw [h.pole,h.temp];exact ps) nz N T n2 budget far A B C D
    (fun k=>by rw [read4];exact rows k)
  rw [h.out] at val
  refine ⟨_,NLABalancedRecoveryStageSequence.execute_sequence _ _ _ _ _ _ _ runA hA ex,
    NLABalancedRecoveryStageSequence.halted_sequence _ _ _ hh,val,?_⟩
  intro x hx;rw [←h.temp] at hx
  exact (frame x hx (by rw [h.out];unfold farOutputAddr;rw [h.temp] at hx;omega)).trans (congrFun h.memory x)
end NLARootBatch.Packed
end
