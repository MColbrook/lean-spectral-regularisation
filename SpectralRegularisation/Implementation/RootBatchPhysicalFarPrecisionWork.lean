module

public import SpectralRegularisation.Implementation.RootBatchPhysicalFarRowWork
public import SpectralRegularisation.Implementation.RootBatchFarTwelveDigitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANodewiseQuotient
theorem far_row_compute12 (s : MachineState) (pc : s.pc=0) (z pole : ℂ)
    (zw : complexWord s.memory (s.indices 132750)=z) (pw : complexWord s.memory (poleRowAddr s)=pole)
    (zs : s.indices 132750+2≤s.indices 31) (ps : poleRowAddr s+2≤s.indices 31) (nz : z≠pole)
    (N T : ℝ) (n2 : 2≤N) (budget : (2*N)^4≤T) (far : ‖z-pole‖⁻¹≤4*T) (A B C D : ℝ)
    (rows : ∀ k : Fin 4, |s.memory (farProductAddr s k.val)-(![A,B,C,D] : Fin 4→ℝ) k|≤
      N*((T⁻¹)^8*(16*N*T)+2*(T⁻¹)^8)) :
    ∃ f,execute routedFarRow 55 s=some f ∧ Halted routedFarRow f ∧
      ‖complexWord f.memory (farOutputAddr s)-((((A-B:ℝ):ℂ)+((C+D:ℝ):ℂ)*Complex.I)/(z-pole))‖≤1/(1000000*N^12) ∧
      (∀ x,x<s.indices 31 → f.memory x=s.memory x) := by
  obtain ⟨runA,hA,_⟩:=program_correct farRowArgs s pc
  let c:={run farRowArgs s with pc:=0}
  have h0:=far_row_config s
  have h : FarRowConfig s c:=⟨h0.first,h0.temp,h0.node,h0.pole,h0.out,h0.memory⟩
  have read4 (k : Fin 4) : fourWord c k.val=s.memory (farProductAddr s k.val):=by
    unfold fourWord;rw [h.first,h.memory]
  obtain ⟨f,ex,hh,val,frame⟩:=measured_far_component12 c rfl z pole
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
