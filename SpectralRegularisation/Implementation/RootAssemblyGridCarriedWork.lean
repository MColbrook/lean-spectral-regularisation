module


public import SpectralRegularisation.Implementation.RootAssemblyGridResumedParentWork
public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalSnapshotWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLARootAssemblyGridCompact NLARootAssemblyGridRadius NLARootAssemblyRetainedCollection

structure Carried (n : ℕ) (s v : MachineState) : Prop where
  saved : v.indices 150082=n
  bad : v.indices 114013=s.indices 114013
  nodes : v.indices 120004=s.indices 120004
  scores : v.indices 114011=s.indices 114011
  cutoff : v.registers 114001=s.registers 114001
  tolerance : v.registers 90000=s.registers 90000
  frontier : protectedEnd n s≤v.indices 31
  protectedMemory : ∀ j,j<protectedEnd n s → v.memory j=s.memory j
  room : v.indices 150100+2*(v.indices 114013*v.indices 114013)+2*v.indices 114013≤v.indices 31

theorem aligned_stop (s sel : MachineState) {A : CMatrix (s.indices 0)} {δ : ℝ} {seed : Program} {p : Parameters}
    (res : NLARootLiteralFirstSelection.Result (s.indices 0) A δ seed p sel) (hn : 2≤s.indices 0)
    (hd : 0<δ) (bad : 0<sel.indices 114013) (e : s.indices 114013=sel.indices 114013)
    (node : s.indices 120004=sel.indices 120004) (scores : s.indices 114011=sel.indices 114011)
    (cut : s.registers 114001=sel.registers 114001) (tol : s.registers 90000=sel.registers 90000)
    (space : protectedEnd (s.indices 0) sel≤s.indices 31)
    (words : ∀ j,j<protectedEnd (s.indices 0) sel → s.memory j=sel.memory j)
    (room : s.indices 150100+2*(s.indices 114013*s.indices 114013)+2*s.indices 114013≤s.indices 31) :
    ∃ t f,execute stoppedShift t {s with pc:=0}=some f ∧ Halted stoppedShift f ∧ t≤19700*(s.indices 0+1)^3 ∧ ValidShift s f := by
  let n:=s.indices 0
  have nspan:=res.reference.nodes_span
  have nodesEnd : sel.indices 120004+2*n≤protectedEnd n sel :=by
    unfold protectedEnd NLARootAssemblyRetainedCollection.destBase;dsimp [n] at *;omega
  have scoresEnd : sel.indices 114011+2*n≤protectedEnd n sel := by
    unfold protectedEnd NLARootAssemblyRetainedCollection.destBase;omega
  have sc : NLARootAssemblyGridCompact.score s=values n (sel.indices 114011) sel := by
    funext j
    unfold NLARootAssemblyGridCompact.score values
    rw [scores];exact words _ (by change sel.indices 114011+2*j.val<protectedEnd n sel;have hi:=j.isLt;change j.val<n at hi;omega)
  have size : (kept s (s.indices 0)).length+s.indices 114013=s.indices 0 := by
    unfold kept;rw [sc,cut,e];exact NLARootAssemblySelectorCount.count res
  have eq (j : Fin n) : oldValue s j=nodes n sel j := by
    simp only [oldValue,readComplex,nodes,NLAPolynomialDegree.readComplex,node]
    have hi:=j.isLt
    rw [words _ (show sel.indices 120004+2*j.val<protectedEnd n sel by omega),
      words _ (show sel.indices 120004+2*j.val+1<protectedEnd n sel by omega)]
  have all : (fun i : Fin n=>oldValue s i)=nodes n sel:=funext eq
  have inject : Function.Injective (fun i : Fin n=>oldValue s i):=all ▸ res.reference.injective
  obtain ⟨t,f,ex,hf,ct,_,_,out⟩:=stopped_shift s hn (by omega) size (by rw [tol,res.saved_delta];exact hd)
    (node ▸ nodesEnd.trans space) (scores ▸ scoresEnd.trans space) room inject
    (by intro j;rw [eq];exact res.reference.node_norm j)
  exact ⟨t,f,ex,hf,ct,out⟩

theorem carried_shift {n : ℕ} (sel v : MachineState) {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p sel) (hn : 2≤n) (hd : 0<δ) (bad : 0<sel.indices 114013)
    (c : Carried n sel v) : ∃ t f,execute parentShift t {v with pc:=0}=some f ∧ Halted parentShift f ∧
      t≤19700*(n+1)^3+3 ∧ ValidShift (restored v) f := by
  let s:=restored v
  have nword : s.indices 0=n := by simp [s,restored,c.saved]
  subst n
  obtain ⟨u,f,ex,h,ct,result⟩:=aligned_stop s sel res hn hd bad (by simpa [s,restored] using c.bad)
    (by simpa [s,restored] using c.nodes) (by simpa [s,restored] using c.scores) c.cutoff c.tolerance
    (by simpa [s,restored] using c.frontier) c.protectedMemory (by simpa [s,restored] using c.room)
  obtain ⟨er,hr⟩:=restore_run v
  have both:=execute_sequence restore stoppedShift {v with pc:=0} s f 2 u er hr ex
  exact ⟨_,_,both,halted_sequence _ _ _ h,by omega,result⟩

end NLARootAssemblyGridOrigin
end
