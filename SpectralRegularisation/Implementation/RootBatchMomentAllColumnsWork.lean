module

public import SpectralRegularisation.Implementation.RootBatchMomentColumnAdvanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed
open scoped BigOperators
def zeroMomentColumn : List Assignment := [.literal 192406 0]
def allMomentColumns := sequenceProgram (program zeroMomentColumn)
  (Scan.code 192406 192408 pairColumnStep)
def MomentColumnsUnchanged (a : MachineState) (j : ℕ) (s : MachineState) : Prop :=
  ∀ x,x<a.indices 31 →
    (∀ i,i<j → x≠momentColumnAddress a i ∧ x≠momentColumnAddress a i+1) → s.memory x=a.memory x
/-- A real counted loop computes all fine-feature columns against one
coarse product. Only support-sized gathers are executed in each iteration. -/
theorem write_all_moment_columns (a : MachineState) (pc : a.pc=0) (n q : ℕ)
    (U : ℕ→ℕ→ℂ) (X : ℕ→ℂ) (labels positions : ℕ→ℕ)
    (width : a.indices 192408=q) (positive : 0<a.indices 192101)
    (rows : (a.indices 190345*a.indices 192407+a.indices 190436)*a.indices 192408+q≤a.indices 192101)
    (column : coarseMomentFeatureId a<a.indices 192101)
    (arena : a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (inputs : ∀ j,j<q → PairMomentOperands (momentColumnState a j) n (U j) X labels positions)
    (safe : ∀ j,j<q → PairMomentSourceSafe (momentColumnState a j) n labels positions) :
    ∃ t f,execute allMomentColumns t a=some f ∧ Halted allMomentColumns f ∧
      t≤q*((∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+111)+3 ∧
      MomentColumnPrefix a n U X q f ∧ MomentColumnsUnchanged a q f := by
  let g:=run zeroMomentColumn a
  let I:=fun j s=>MomentColumnPrefix a n U X j s ∧ MomentColumnsUnchanged a j s
  let fee:=(∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+109
  obtain ⟨zero,hg,_⟩:=program_correct zeroMomentColumn a pc
  have idx (k : ℕ) (hk : k≠192406) : g.indices k=a.indices k := by
    simp [g,zeroMomentColumn,run,applyAssignment,destination,value,Function.update_apply,hk]
  have init : I 0 g := by
    refine ⟨?_,fun _ _ _=>congrFun (run_memory zeroMomentColumn a) _⟩
    constructor
    · simp [g,zeroMomentColumn,run,applyAssignment,destination,value]
    · simpa using idx 31 (by decide)
    · intro k _ hk _;exact idx k hk
    · intro k _;exact congrFun (run_reals zeroMomentColumn a) k
    · intro x _ _;exact congrFun (run_memory zeroMomentColumn a) x
    · intro i impossible;omega
  have pass (j : ℕ) (s : MachineState) (less : j<q) (hist : I j s)
      (_count : s.indices 192406=j) (_limit : s.indices 192408=q) :
      ∃ t f,execute pairColumnStep t {s with pc:=0}=some f ∧ Halted pairColumnStep f ∧
        t≤fee ∧ I (j+1) f ∧ f.indices 192406=j+1 ∧ f.indices 192408=q := by
    obtain ⟨t,f,ex,hf,cost,next,frame⟩:=advance_moment_column hist.1 positive less rows column arena
      (inputs j less) (safe j less)
    refine ⟨t,f,ex,hf,cost,⟨next,?_⟩,next.count,?_⟩
    · intro x hx away
      have grown : a.indices 31≤s.indices 31 := by rw [hist.1.front];omega
      exact (frame x (lt_of_lt_of_le hx grown) (away j (by omega)).1 (away j (by omega)).2).trans
        (hist.2 x hx (fun i hi=>away i (by omega)))
    · exact (next.indices 192408 (by decide +kernel) (by decide) (by decide)).trans width
  obtain ⟨t,f,ex,hf,cost,done,_,_⟩:=scan_by_local_price 192406 192408 q pairColumnStep I
    (fun _=>fee) pass g init init.1.count ((idx 192408 (by decide)).trans width)
  let result:=relocateState (program zeroMomentColumn).length {f with pc:=Scan.finish pairColumnStep}
  have final : I q result := ⟨⟨done.1.count,done.1.front,done.1.indices,done.1.registers,done.1.original,done.1.done⟩,done.2⟩
  refine ⟨1+1+t,result,execute_sequence _ _ _ _ _ _ _ zero hg ex,halted_sequence _ _ _ hf,?_,final⟩
  have bound : t≤q*(fee+2)+1 := by simpa using cost
  change 1+1+t≤q*((∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+111)+3
  have feeEq : fee+2=(∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+111 := by
    dsimp [fee]
  rw [feeEq] at bound
  omega
#print axioms write_all_moment_columns
end NLARootBatch.MomentConstruction
end
