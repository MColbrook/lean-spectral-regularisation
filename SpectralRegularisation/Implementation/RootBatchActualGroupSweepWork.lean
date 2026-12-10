module

public import SpectralRegularisation.Implementation.RootBatchHybridRowSnapshotWork
public import SpectralRegularisation.Implementation.RootBatchHybridGroupLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def rowSnapshot (a : MachineState) (j : ℕ) : MachineState :=
  {a with pc:=0,indices:=Function.update a.indices 132752 j}
def sweepOutput (a : MachineState) (j : ℕ) := a.indices 31+2+2*j

structure SweepProgress (a : MachineState) (want : ℕ→ℂ) (tol : ℝ) (j : ℕ) (s : MachineState) : Prop where
  frontier : s.indices 31=a.indices 31
  metadata : ∀ q : ℕ, 132700 ≤ q → q≠132752 → s.indices q=a.indices q
  scale : s.registers 132734=a.registers 132734
  original : ∀ x,x<a.indices 31 → s.memory x=a.memory x
  rows : ∀ i<j,‖complexWord s.memory (sweepOutput a i)-want i‖≤tol

theorem sweep_inputs {a s : MachineState} {want : ℕ→ℂ} {tol : ℝ} {j : ℕ}
    (h : SweepProgress a want tol j s) (idx : s.indices 132752=j) :
    RowReadFrame (rowSnapshot a j) {s with pc:=0} := by
  refine ⟨?_,?_,h.scale,h.original⟩
  · simpa [rowSnapshot] using h.frontier
  · intro i hi;by_cases eq : i=132752
    · subst i;simpa [rowSnapshot] using idx
    · simpa [rowSnapshot,Function.update_of_ne eq] using h.metadata i hi eq

theorem advance_sweep {a s f : MachineState} {want : ℕ→ℂ} {tol : ℝ} {j t : ℕ}
    (cur : SweepProgress a want tol j s) (run : execute hybridRow t {s with pc:=0}=some f)
    (value : ‖complexWord f.memory (sweepOutput a j)-want j‖≤tol)
    (write : ∀ x,x≠a.indices 31 → x≠a.indices 31+1 → x≠sweepOutput a j → x≠sweepOutput a j+1 → f.memory x=s.memory x) :
    SweepProgress a want tol (j+1) (countedLoopBump (relocateState 1 f) 132752 132758 0) := by
  obtain ⟨front,ix,rs⟩:=hybrid_registers run
  refine ⟨?_,?_,(rs _ (by decide)).trans cur.scale,?_,?_⟩
  · simpa [countedLoopBump,relocateState] using front.trans cur.frontier
  · intro q hi ne
    simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using (ix q hi).trans (cur.metadata q hi ne)
  · intro x hx
    exact (write x (by omega) (by omega) (by unfold sweepOutput;omega) (by unfold sweepOutput;omega)).trans (cur.original x hx)
  · intro i hi
    by_cases eq : i=j
    · subst i;exact value
    · have cmp : complexWord f.memory (sweepOutput a i)=complexWord s.memory (sweepOutput a i):=by
        apply Complex.ext
        · apply write <;> unfold sweepOutput <;> omega
        · apply write <;> unfold sweepOutput <;> omega
      change ‖complexWord f.memory (sweepOutput a i)-want i‖≤tol
      rw [cmp];exact cur.rows i (by omega)

theorem actual_group_sweep (a : MachineState) (pc : a.pc=0) (rows r : ℕ) (dim : a.indices 132701=rows)
    (rawWidth : a.indices 132755=r) (start : a.indices 132752=0) (one : a.indices 132758=1)
    (N T : ℝ) (n2 : 2≤N) (tp : 0<T) (budget : (2*N)^4≤T) (scale : a.registers 132734=T)
    (z : ℂ) (poles numer : ℕ→ℂ) (v : ℕ→Fin 4→ℝ) (nz : ∀ i<rows,z≠poles i)
    (spacing : ∀ i<rows,∀ j<rows,i≠j → T⁻¹≤‖poles i-poles j‖)
    (source : ∀ i<rows,RawRowInputs (rowSnapshot a i) N T z (poles i) (numer i) (v i)) :
    ∃ t f,execute hybridScan t a=some f ∧ Halted hybridScan f ∧
      t≤84*rows+18*r+1 ∧ (∀ i<rows,‖complexWord f.memory (sweepOutput a i)-numer i/(z-poles i)‖≤1/(1000000*N^12)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  classical
  let want:=fun i=>numer i/(z-poles i)
  let tol:=1/(1000000*N^12)
  let flag:=fun i=>decide (‖z-poles i‖<1/(4*T))
  have unique (i : ℕ) (hi : i<rows) (j : ℕ) (hj : j<rows) (u : flag i=true) (v : flag j=true) : i=j:=by
    have e:=tiny_unique (fun k : Fin rows=>poles k.val) z T tp
      (fun l k ne=>spacing l.val l.isLt k.val k.isLt (fun eq=>ne (Fin.ext eq)))
      (⟨i,hi⟩:Fin rows) (⟨j,hj⟩:Fin rows) (of_decide_eq_true u) (of_decide_eq_true v)
    exact congrArg Fin.val e
  have initial : SweepProgress a want tol 0 a:=⟨rfl,fun _ _ _=>rfl,rfl,fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  apply Exists.elim (execute_hybrid_scan a pc rows r dim start one flag unique (SweepProgress a want tol) initial ?_)
  · intro t h;obtain ⟨f,ex,halt,_,res,cost⟩:=h
    exact ⟨t,f,ex,halt,cost,res.rows,res.original⟩
  · intro j s hj _ idx _ _ cur
    have qq:=sweep_inputs cur idx
    have ls : (rowSnapshot a j).registers 132734=T:=scale
    obtain ⟨t,f,ex,h,c,val,mem⟩:=hybrid_from_snapshot rfl qq (source j hj) tp ls n2 budget (nz j hj)
    have width : (rowSnapshot a j).indices 132755=r:=by simpa [rowSnapshot] using rawWidth
    have addr : farOutputAddr (rowSnapshot a j)=sweepOutput a j:=by simp [farOutputAddr,sweepOutput,rowSnapshot]
    have front : (rowSnapshot a j).indices 31=a.indices 31:=by simp [rowSnapshot]
    rw [addr] at val mem
    rw [front] at mem
    refine ⟨t,f,ex,h,?_,advance_sweep cur ex val mem⟩
    simpa [flag,width] using c
end NLARootBatch.Packed
end
