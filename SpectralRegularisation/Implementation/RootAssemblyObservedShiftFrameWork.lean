module

public import SpectralRegularisation.Implementation.RootAssemblyGridCarriedWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedRetainedCountWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentMatrixViewWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentParameterFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLARootAssemblyGridCompact NLARootAssemblyGridRadius NLARootAssemblyRetainedCollection
theorem aligned_current_framed (s sel:MachineState) (hn:2≤s.indices 0)
    (nspan:sel.indices 120004+2*s.indices 0≤sel.indices 31)
    (count:(NLARootAssemblyRetainedLabels.labels (values (s.indices 0) (sel.indices 114011) sel) ((sel.registers 114001)^2) (s.indices 0)).length+sel.indices 114013=s.indices 0)
    (simple:Function.Injective (nodes (s.indices 0) sel)) (bounds:∀ i:Fin (s.indices 0),‖nodes (s.indices 0) sel i‖≤2)
    (delta:0<sel.registers 90000) (bad : 0<sel.indices 114013) (e : s.indices 114013=sel.indices 114013)
    (node : s.indices 120004=sel.indices 120004) (scores : s.indices 114011=sel.indices 114011)
    (cut : s.registers 114001=sel.registers 114001) (tol : s.registers 90000=sel.registers 90000)
    (space : protectedEnd (s.indices 0) sel≤s.indices 31)
    (words : ∀ j,j<protectedEnd (s.indices 0) sel → s.memory j=sel.memory j)
    (room : s.indices 150100+2*(s.indices 114013*s.indices 114013)+2*s.indices 114013≤s.indices 31) :
    ∃ t f,execute stoppedShift t {s with pc:=0}=some f ∧ Halted stoppedShift f ∧ t≤19700*(s.indices 0+1)^3 ∧ (∀ j,j<s.indices 31 → f.memory j=s.memory j) ∧ (∀ j,111≤j → f.indices j=s.indices j ∧ f.registers j=s.registers j) ∧ ValidShift s f := by
  let n:=s.indices 0
  have nodesEnd : sel.indices 120004+2*n≤protectedEnd n sel :=by
    unfold protectedEnd NLARootAssemblyRetainedCollection.destBase;dsimp [n] at *;omega
  have scoresEnd : sel.indices 114011+2*n≤protectedEnd n sel := by
    unfold protectedEnd NLARootAssemblyRetainedCollection.destBase;omega
  have sc : NLARootAssemblyGridCompact.score s=values n (sel.indices 114011) sel := by
    funext j
    unfold NLARootAssemblyGridCompact.score values
    rw [scores];exact words _ (by change sel.indices 114011+2*j.val<protectedEnd n sel;have hi:=j.isLt;change j.val<n at hi;omega)
  have size : (kept s (s.indices 0)).length+s.indices 114013=s.indices 0 := by
    unfold kept;rw [sc,cut,e];exact count
  have eq (j : Fin n) : oldValue s j=nodes n sel j := by
    simp only [oldValue,readComplex,nodes,NLAPolynomialDegree.readComplex,node]
    have hi:=j.isLt
    rw [words _ (show sel.indices 120004+2*j.val<protectedEnd n sel by omega),
      words _ (show sel.indices 120004+2*j.val+1<protectedEnd n sel by omega)]
  have all : (fun i : Fin n=>oldValue s i)=nodes n sel:=funext eq
  have inject : Function.Injective (fun i : Fin n=>oldValue s i):=all ▸ simple
  obtain ⟨t,f,ex,hf,ct,frame,regs,out⟩:=stopped_shift s hn (by omega) size (by rw [tol];exact delta)
    (node ▸ nodesEnd.trans space) (scores ▸ scoresEnd.trans space) room inject
    (by intro j;rw [eq];exact bounds j)
  exact ⟨t,f,ex,hf,ct,fun j hj=>frame j (Or.inl hj),regs,out⟩

theorem carried_current_framed {n:ℕ} (sel v:MachineState) (hn:2≤n)
    (nspan:sel.indices 120004+2*n≤sel.indices 31)
    (count:(NLARootAssemblyRetainedLabels.labels (values n (sel.indices 114011) sel) ((sel.registers 114001)^2) n).length+sel.indices 114013=n)
    (simple:Function.Injective (nodes n sel)) (bounds:∀ i:Fin n,‖nodes n sel i‖≤2)
    (delta:0<sel.registers 90000) (bad:0<sel.indices 114013) (c:Carried n sel v):
    ∃ t f,execute parentShift t {v with pc:=0}=some f ∧ Halted parentShift f ∧
      t≤19700*(n+1)^3+3 ∧ (∀ j,j<v.indices 31 → f.memory j=v.memory j) ∧ (∀ j,111≤j → j≠150110 → f.indices j=v.indices j ∧ f.registers j=v.registers j) ∧ ValidShift (restored v) f :=by
  let s:=restored v
  have nword:s.indices 0=n:=by simp [s,restored,c.saved]
  subst n
  obtain ⟨u,f,ex,h,ct,low,hi,result⟩:=aligned_current_framed s sel hn nspan count simple bounds delta bad (by simpa [s,restored] using c.bad)
    (by simpa [s,restored] using c.nodes) (by simpa [s,restored] using c.scores) c.cutoff c.tolerance
    (by simpa [s,restored] using c.frontier) c.protectedMemory (by simpa [s,restored] using c.room)
  obtain ⟨er,hr⟩:=restore_run v
  have both:=execute_sequence restore stoppedShift {v with pc:=0} s f 2 u er hr ex
  refine ⟨_,_,both,halted_sequence _ _ _ h,by omega,?_,?_,result⟩
  · intro j hj;exact low j (by simpa [s,restored] using hj)
  · intro j hj nz
    refine ⟨?_,(hi j hj).2⟩
    change f.indices j=v.indices j
    rw [(hi j hj).1]
    have ne:j≠0:=by omega
    simp [s,restored,nz,ne]
end NLARootAssemblyGridOrigin

namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalContinuation NLARootAssemblyGridOrigin NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator
/-- A genuine post-correction rescan supplies all old spectral data for the
fixed separation-grid routine on the parent after the child returns. -/
theorem shifted_current_reference_framed {p:Parameters} {A base:CMatrix p.n} {j scanTime:ℕ} {b r f v:MachineState}
    (h:RoundObservation p A base j b r f) (ctl:RoundControls p b)
    (scan:execute secondSelector scanTime {b with pc:=0}=some f)
    (bad:0<f.indices 114013) (carry:Carried p.n f v):
    ∃ t o,execute parentShift t {v with pc:=0}=some o ∧ Halted parentShift o ∧
      t≤19700*(p.n+1)^3+3 ∧ (∀ j,j<v.indices 31 → o.memory j=v.memory j) ∧ (∀ j,111≤j → j≠150110 → o.indices j=v.indices j ∧ o.registers j=v.registers j) ∧ ValidShift (restored v) o :=by
  have bound:=NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ h.left_inverse h.diagonalization h.ledger.norm
  have spans:=frame_spans h.frame h.live
  obtain ⟨_,_,_,_,_,_,_,V⟩:=current_assembly_matrix h
  obtain ⟨_,_,_,_,old⟩:=read_after_selector h.frame h.live
  have vals:nodes p.n f=physicalValues p.n b:=V.trans old
  have delta:=rescan_parameter_words ctl scan
  exact carried_current_framed f v p.order spans.nodes (current_retained_dimension h)
    (vals ▸ h.injective) (fun i=>by rw [vals];exact bound i) (delta.1 ▸ p.delta_positive) bad carry
end NLARootIndividualReference
end
