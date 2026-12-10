module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorCursorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 1250000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence

/-- One physical loop cycle writes the true original numerator row, appends
its matching oriented pole, advances both destinations and returns to the guard. -/
theorem numerator_cursor_step {n r l F G start count matrix poles u : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {origin : ℕ→ℝ} {s : MachineState}
    (inv : NumeratorCursor left D levels F G start count matrix poles u origin s)
    (fv : F≤matrix) (raw : G≤matrix) (sep : matrix+2*(count*numeratorWidth left r l)≤poles)
    (limit : start+count≤n) (inside : u<count) :
    let i : Fin n:=⟨start+u,by omega⟩
    ∃ t e, execute (collectNumeratorRows left) t s=some e ∧
      NumeratorCursor left D levels F G start count matrix poles (u+1) origin e ∧
      t≤rowPrice D left levels i := by
  intro i
  let width:=numeratorWidth left r l
  obtain ⟨t,f,ex,hf,cost,words,rowFrame,pole⟩:=materialize_numerator_row D left levels s inv.pc i inv.view inv.operands
    inv.rank inv.dim (raw.trans (by rw [inv.cursor];omega))
  have ports:=sorted_numerator_ports ex
  let a:MachineState:={f with pc:=0}
  have one : a.indices 181235=1:=(ports _ (Or.inr (by decide))).trans inv.one
  obtain ⟨ep,hp,node,pf,aid,pid,endPorts⟩:=append_numerator_pole a rfl one
  have join:=execute_sequence _ _ _ _ _ _ _ ex hf ep
  have stop:=halted_sequence (sortedNumeratorRow left) _ _ hp
  let body:=numeratorCycleBody left
  let result:=relocateState (sortedNumeratorRow left).length (appendedNumeratorPole a)
  let e:=afterNumeratorRow (relocateState 1 result)
  have begin:=numerator_loop_enter body s inv.pc (by rw [inv.rank,inv.stop];omega)
  obtain ⟨core,last⟩:=numerator_loop_body body s result (t+1+5) inv.pc join stop
  have back:=numerator_loop_return body _ last
  have trace:=NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ begin core
  have all:=NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ trace back
  have endIndex (k : ℕ) (perm : numeratorPort k) (rnk : k≠178101)
      (x : k≠181239) (y : k≠181233) (z : k≠181214) : e.indices k=s.indices k :=
    (after_numerator_index_frame _ _ rnk).trans ((endPorts k x y z).trans (ports k perm))
  have pcur : a.indices 181233=poles+2*u := (ports _ (Or.inr (by decide))).trans inv.pole_cursor
  have nextRow : e.indices 181214=matrix+2*((u+1)*width) := by
    rw [show e.indices 181214=(appendedNumeratorPole a).indices 181214 from after_numerator_index_frame _ _ (by decide),aid]
    change f.indices 181214+f.indices 181234=_
    rw [ports _ (Or.inl (by decide)),ports _ (Or.inr (by decide)),inv.cursor,inv.stride]
    dsimp only [width];ring
  have nextPole : e.indices 181233=poles+2*(u+1) := by
    rw [show e.indices 181233=(appendedNumeratorPole a).indices 181233 from after_numerator_index_frame _ _ (by decide),pid,pcur]
    change poles+2*u+f.indices 181236=_
    rw [ports _ (Or.inr (by decide)),inv.two];omega
  have region : matrix≤poles:=by omega
  have frame (x : ℕ) (lo : x<matrix) : e.memory x=s.memory x := by
    have oldRow:=rowFrame x (Or.inl (by rw [inv.cursor];omega))
    exact (pf x (Or.inl (by rw [pcur];omega))).trans oldRow
  have viewPorts (k : ℕ) (klo : k∈[114003,114352,120002,120003,120004]) : e.indices k=s.indices k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at klo
    rcases klo with rfl|rfl|rfl|rfl|rfl <;> apply endIndex <;> first | exact Or.inl (by decide) | decide
  have operandPorts (k : ℕ) (klo : k∈[181210,181211,181212,181213]) : e.indices k=s.indices k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at klo
    rcases klo with rfl|rfl|rfl|rfl <;> apply endIndex <;> first | exact Or.inl (by decide) | decide
  have top : e.indices 31=poles+2*count:=(endIndex _ (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.top
  have nextRank : e.indices 178101=start+(u+1) := by
    change result.indices 178101+result.indices 181235=_
    have lit : result.indices 178101=s.indices 178101 :=
      (endPorts 178101 (by decide) (by decide) (by decide)).trans (ports 178101 (Or.inl (by decide)))
    have unit : result.indices 181235=1 := (endPorts 181235 (by decide) (by decide) (by decide)).trans one
    rw [lit,unit,inv.rank];omega
  have nextRows : NumeratorRows left D levels start (u+1) matrix poles e.memory := by
    apply append_numerator_rows (b:=f.memory) inv.rows i rfl inside sep
    · intro j hj;simpa only [inv.cursor] using words j hj
    · intro x hx;exact rowFrame x (by simpa only [inv.cursor] using hx)
    · change NLAPolynomialDegree.readComplex (appendedNumeratorPole a).memory (poles+2*u) 0=_
      rw [←pcur,node];exact pole
    · intro x hx;exact pf x (by simpa only [pcur] using hx)
  refine ⟨_,e,all,⟨rfl,?_,nextRank,?_,?_,?_,nextRow,nextPole,?_,?_,?_,top,
    inv.view.transport (by rw [top];omega) (fun x hx=>frame x (hx.trans_le fv)) viewPorts,
    inv.operands.transport (fun x hx=>frame x (hx.trans_le raw)) operandPorts,nextRows,
    fun x hx=>(frame x hx).trans (inv.prefix_memory x hx)⟩,?_⟩
  · exact (endIndex _ (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.dim
  · exact (endIndex _ (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.stop
  · exact (endIndex _ (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.first
  · exact (endIndex _ (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.pole_base
  · exact (endIndex _ (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.stride
  · exact (endIndex _ (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.one
  · exact (endIndex _ (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)).trans inv.two
  · dsimp only [rowPrice]
    omega
end NLARootBatch.ReferenceTransport
end
