module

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

structure Directions (n : ℕ) (s f : MachineState) (i : Fin n) : Prop where
  dimension : f.indices 0=n
  current_B : f.indices 120001=s.indices 120001
  current_X : f.indices 120002=s.indices 120002
  current_W : f.indices 120003=s.indices 120003
  current_nodes : f.indices 120004=s.indices 120004
  original : ∀ k,k<s.indices 31 → f.memory k=s.memory k
  grows : s.indices 31 ≤ f.indices 31
  spans : ∀ k,110012 ≤ k → k ≤ 110015 → f.indices k+2*n ≤ f.indices 31
  row_lower : length ((matrix n s 120003) i) ≤ f.registers 129031
  row_upper : f.registers 129031 ≤ (101/100)*length ((matrix n s 120003) i)
  col_lower : length (fun j=>matrix n s 120002 j i) ≤ f.registers 129032
  col_upper : f.registers 129032 ≤ (101/100)*length (fun j=>matrix n s 120002 j i)
  left : readVector n f.memory (f.indices 110014)=
    adjustedColumn (matrix n s 120002) (matrix n s 120003) (nominal ((matrix n s 120003) i) (f.registers 129031))
  right : readVector n f.memory (f.indices 110015)=
    adjustedRow (matrix n s 120002) (matrix n s 120003) (nominal (fun j=>matrix n s 120002 j i) (f.registers 129032))
  coordinates_left : readVector n f.memory (f.indices 110012)=
    (matrix n s 120003).mulVec (readVector n f.memory (f.indices 110014))
  coordinates_right : readVector n f.memory (f.indices 110013)=
    vecMul (readVector n f.memory (f.indices 110015)) (matrix n s 120002)

theorem directions_of_run {n : ℕ} {s nominalState a f : MachineState} {i : Fin n}
    (h : SourceNominals n s nominalState i) (abi : Bound n s a)
    (ar : a.registers=nominalState.registers) (am : a.memory=nominalState.memory)
    (adjust : Adjusted a f)
    (xspan : s.indices 120002+2*(n*n) ≤ s.indices 31)
    (wspan : s.indices 120003+2*(n*n) ≤ s.indices 31)
    (xw : matrix n s 120002*matrix n s 120003=1) (wx : matrix n s 120003*matrix n s 120002=1) :
    Directions n s f i := by
  have dim:=abi.dim
  subst n
  let n:=a.indices 0
  let X:=matrix n s 120002
  let W:=matrix n s 120003
  have eqX : inputX a=X := by
    change readMatrix a.memory (a.indices 110001) n=readMatrix s.memory (s.indices 120002) n
    rw [am,abi.x]
    exact matrix_prefix _ _ _ _ _ xspan h.original_words
  have eqW : inputY a=W := by
    change readMatrix a.memory (a.indices 110002) n=readMatrix s.memory (s.indices 120003) n
    rw [am,abi.w]
    exact matrix_prefix _ _ _ _ _ wspan h.original_words
  have rwc : f.registers 129031=nominalState.registers 129031 :=
    (adjust.persistent.reals _ (by unfold ProtectedReal;omega)).trans (congrFun ar _)
  have rxc : f.registers 129032=nominalState.registers 129032 :=
    (adjust.persistent.reals _ (by unfold ProtectedReal;omega)).trans (congrFun ar _)
  let u0:=nominal (W i) (f.registers 129031)
  let v0:=nominal (fun j=>X j i) (f.registers 129032)
  have pu : readVector n a.memory (a.indices 129028)=u0 := by
    dsimp only [u0];rw [rwc,am,abi.usrc];exact h.row_words
  have pv : readVector n a.memory (a.indices 129029)=v0 := by
    dsimp only [v0];rw [rxc,am,abi.vsrc];exact h.col_words
  have left:=adjust.actual_left
  have right:=adjust.actual_right
  have cl:=adjust.ref_left
  have cr:=adjust.ref_right
  rw [eqX,eqW,pu] at left cl
  rw [eqX,eqW,pv] at right cr
  have coords:=adjusted_reference_coordinates X W xw wx u0 v0
  have oldfront : s.indices 31 ≤ a.indices 31 := by rw [abi.front];omega
  have bx (k : ℕ) (hk : 120000 ≤ k) : f.indices k=a.indices k :=
    adjust.persistent.high _ (by omega) (Or.inr (by omega))
  refine ⟨adjust.dimension,(bx _ (by decide)).trans abi.b,(bx _ (by decide)).trans abi.xold,
    (bx _ (by decide)).trans abi.wold,(bx _ (by decide)).trans abi.nodes,?_,?_,?_,
    rwc ▸ h.row_lower,rwc ▸ h.row_upper,rxc ▸ h.col_lower,rxc ▸ h.col_upper,left,right,?_,?_⟩
  · intro k hk
    exact (adjust.persistent.memory k (Or.inl (hk.trans_le oldfront))).trans
      ((congrFun am k).trans (h.original_words k hk))
  · rw [adjust.frontier]
    exact oldfront.trans ((vector_fresh_span a 0).1.trans (by
      have hh:=(vector_fresh_span a 0).2;omega))
  · intro k lo hi
    have e (o : Fin 6) : f.indices (110010+o.val)+2*a.indices 0 ≤ f.indices 31 := by
      rw [adjust.persistent.parameters.vector_base o,adjust.frontier];exact (vector_fresh_span a o).2
    interval_cases k
    · exact e 2
    · exact e 3
    · exact e 4
    · exact e 5
  · rw [left,coords.1]
    exact cl
  · rw [right,coords.2]
    exact cr

def sourceDirections : Program := sequenceProgram sourceNominals
  (sequenceProgram (NLANaturalIndexCode.program args) adjustProgram)

theorem source_directions {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) (flag : s.indices 120190=3) :
    ∃ (t : ℕ) (f : MachineState) (i : Fin n),execute sourceDirections t {s with pc:=0}=some f ∧
      Halted sourceDirections f ∧
      t ≤ NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+500*(n+1)^2+178*n+
        16*NLARootFirstIndividualUpdate.basisExponent n p.L+251 ∧
      Qterm p<‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes n s) i ∧ Directions n s f i := by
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
  exact { directions_of_run nom abi regs mem ad h.reference.x_span h.reference.w_span
    h.reference.inverse.1 h.reference.inverse.2 with }

end NLARootTerminalExecution
end
