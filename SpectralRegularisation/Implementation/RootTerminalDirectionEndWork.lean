module

public import SpectralRegularisation.Implementation.RootTerminalSourceDirectionsWork
public import SpectralRegularisation.Implementation.RootTerminalBindDirectionsWork
public import SpectralRegularisation.Implementation.RootTerminalAdjustWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalExecution
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLARootTerminalDirection NLARootTerminalAdjust NLARootTerminalNominal NLARootLiteralFirstSelection
  NLAIndividualAllocatedDirectionsState NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLAMatrixMemoryRefinement NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def directionEnd (n front : ℕ) :=
  front+10*n+NLAIndividualPhysicalSigns.arenaLength n+2*(n*n)+12*n

theorem source_directions_frontier {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) (flag : s.indices 120190=3) :
    ∃ (t : ℕ) (f : MachineState) (i : Fin n),execute sourceDirections t {s with pc:=0}=some f ∧
      Halted sourceDirections f ∧
      t ≤ NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+500*(n+1)^2+178*n+
        16*NLARootFirstIndividualUpdate.basisExponent n p.L+251 ∧
      Qterm p<‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes n s) i ∧ Directions n s f i ∧ f.indices 31=directionEnd n (s.indices 31) := by
  obtain ⟨u,v,i,ev,hv,cu,violate,nom⟩:=source_nominals h flag
  obtain ⟨ea,ha,ports,mem,regs⟩:=args_correct nom
  let a:={prepared v with pc:=0}
  have abi : Bound n s a:={ports with}
  have ord : 2 ≤ n:=h.parameter_n ▸ p.order
  obtain ⟨k,f,ef,hf,ck,ad⟩:=adjust_correct a rfl (by rw [abi.dim];omega)
    (by rw [abi.x,abi.dim,abi.front];have:=h.reference.x_span;omega)
    (by rw [abi.w,abi.dim,abi.front];have:=h.reference.w_span;omega)
    (by rw [abi.usrc,abi.dim,abi.front];omega) (by rw [abi.vsrc,abi.dim,abi.front];omega)
  have inner:=execute_sequence _ _ _ _ _ _ _ ea ha ef
  have hh:=halted_sequence (NLANaturalIndexCode.program args) adjustProgram _ hf
  rw [abi.dim] at ck
  refine ⟨u+1+(19+1+k),_,i,execute_sequence _ _ _ _ _ _ _ ev hv inner,halted_sequence _ _ _ hh,
    by omega,violate,?_⟩
  constructor
  · exact { directions_of_run nom abi regs mem ad h.reference.x_span h.reference.w_span
      h.reference.inverse.1 h.reference.inverse.2 with }
  · change f.indices 31=_
    rw [ad.frontier]
    unfold memoryEnd directionEnd
    rw [abi.front,abi.dim]

end NLARootTerminalExecution
end
