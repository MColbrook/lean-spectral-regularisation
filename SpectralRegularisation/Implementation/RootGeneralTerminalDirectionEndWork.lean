module

public import SpectralRegularisation.Implementation.RootGeneralTerminalDirectionsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopDirectionsWork
public import SpectralRegularisation.Implementation.RootTerminalDirectionEndWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalDirection NLARootTerminalAdjust NLARootTerminalNominal NLARootLiteralFirstSelection
  NLAIndividualAllocatedDirectionsState NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
  NLAMatrixMemoryRefinement NLARootRecurrentSelector NLARootIndividualReference NLARootInstalledArrayViews
open scoped Matrix.Norms.L2Operator

theorem loop_directions_end_terminal {p : Parameters} {b r s : MachineState}
    (fit : InstalledNorms p b) (h : LoopScan p b r s) (frame : Frame b s) (terminal : ¬accelerated p) (bad : s.indices 114013≠0)
    (words : ∀ i : Fin p.n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 114002) i.val=(columnNormSq p.n b i:ℂ) ∧
      NLAPolynomialDegree.readComplex s.memory (s.indices 114003) i.val=(rowNormSq p.n b i:ℂ)) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin p.n),
      execute recurringDirections ticks {s with pc:=0}=some f ∧ Halted recurringDirections f ∧
      ticks ≤ NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+500*(p.n+1)^2+178*p.n+16*recurringBits p+255 ∧
      Qterm p<‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes p.n s) i ∧ Directions p.n s f i ∧ f.indices 31=directionEnd p.n (s.indices 31) := by
  let n:=p.n
  obtain ⟨u,v,i,ev,hv,cu,violate,nom⟩:=loop_fixed_recurrent_nominals_terminal fit h frame terminal bad words
  obtain ⟨_,_,xe,we,_⟩:=read_after_selector frame h.spans
  have x0 : matrix n s 120002=physicalX n b:=(matrix_words s (s.indices 120002) n).trans xe
  have w0 : matrix n s 120003=physicalW n b:=(matrix_words s (s.indices 120003) n).trans we
  have xw : matrix n s 120002*matrix n s 120003=1:=by rw [x0,w0];exact h.right_inverse
  have wx : matrix n s 120003*matrix n s 120002=1:=by rw [w0,x0];exact h.left_inverse
  have xs : s.indices 120002+2*(n*n) ≤ s.indices 31:=by
    rw [frame.ports _ (by decide)];simpa only [Nat.mul_assoc] using h.spans.right.trans frame.grows
  have ws : s.indices 120003+2*(n*n) ≤ s.indices 31:=by
    rw [frame.ports _ (by decide)];simpa only [Nat.mul_assoc] using h.spans.inverse.trans frame.grows

  obtain ⟨ea,ha,ports,mem,regs⟩:=args_correct nom
  let a:={NLARootTerminalAdjust.prepared v with pc:=0}
  have abi : Bound n s a:={ports with}
  have ord : 2 ≤ n:=p.order
  obtain ⟨k,f,ef,hf,ck,ad⟩:=adjust_correct a rfl (by rw [abi.dim];omega)
    (by rw [abi.x,abi.dim,abi.front];have:=xs;omega)
    (by rw [abi.w,abi.dim,abi.front];have:=ws;omega)
    (by rw [abi.usrc,abi.dim,abi.front];omega) (by rw [abi.vsrc,abi.dim,abi.front];omega)
  have inner:=execute_sequence _ _ _ _ _ _ _ ea ha ef
  have hh:=halted_sequence (NLANaturalIndexCode.program args) adjustProgram _ hf
  rw [abi.dim] at ck
  dsimp only [n] at ck
  refine ⟨u+1+(19+1+k),_,i,execute_sequence _ _ _ _ _ _ _ ev hv inner,halted_sequence _ _ _ hh,
    by omega,violate,?_⟩
  constructor
  · exact { directions_of_run nom abi regs mem ad xs ws xw wx with }
  · change f.indices 31=_
    rw [ad.frontier]
    unfold memoryEnd directionEnd
    rw [abi.front,abi.dim]
#print axioms loop_directions_end_terminal
end NLARootTerminalContinuation
end
