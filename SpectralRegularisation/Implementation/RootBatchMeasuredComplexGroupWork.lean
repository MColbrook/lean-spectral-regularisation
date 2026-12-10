module

public import SpectralRegularisation.Implementation.RootBatchPreparedGroupRowFactsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

theorem hybrid_scan_ports {a f : MachineState} {t : ℕ} (ex : execute hybridScan t a=some f) :
    f.indices 31=a.indices 31 ∧ f.indices 132701=a.indices 132701 := by
  constructor <;> exact execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) ex

def measuredGroupProgram := sequenceProgram (componentChain fourCalls) hybridScan

/-- One packed product for the entire complex group. Each physical denominator
is tested, exact exceptional work is charged at most once, and all normalized
coordinate outputs coexist when the scan terminates. -/
theorem measured_group_coordinates {N b rows w r : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N b rows w mat) (n2 : 2≤N)
    (z : ℂ) (poles : ℕ→ℂ) (original : OriginalNumeratorRows a rows w mat z poles)
    (rawWidth : a.indices 132755=r) (start : a.indices 132752=0) (one : a.indices 132758=1)
    (scale : a.registers 132734=groupScale b) (nz : ∀ i<rows,z≠poles i)
    (spacing : ∀ i<rows,∀ j<rows,i≠j → (groupScale b)⁻¹≤‖poles i-poles j‖) :
    ∃ t f,execute measuredGroupProgram t a=some f ∧ Halted measuredGroupProgram f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+84*rows+18*r+2 ∧
      f.indices 31=a.indices 31+4*(w+rows) ∧ f.indices 132701=rows ∧
      (∀ i<rows,‖complexWord f.memory (a.indices 31+4*(w+rows)+2+2*i)-
        trueComplexProduct a w mat i/(z-poles i)‖≤1/(1000000*(N:ℝ)^12)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨t,g,ex,h,clk,top,keep,words⟩:=four_complex_components a pc scene
  let c:={g with pc:=0}
  have fr : GroupFrame a c:=⟨keep.ix,keep.reg,keep.old,keep.frontier⟩
  have ct : c.indices 31=a.indices 31+4*(w+rows):=top
  have tp : 0<groupScale b:=by unfold groupScale;positivity
  have prec : (2*(N:ℝ))^4≤groupScale b:=by unfold groupScale;exact_mod_cast scene.parameters.budget
  obtain ⟨u,f,scan,done,cost,outputs,oldMem⟩:=actual_group_sweep c rfl rows r
    ((fr.ix _ (by decide)).trans scene.parameters.height) ((fr.ix _ (by decide)).trans rawWidth)
    ((fr.ix _ (by decide)).trans start) ((fr.ix _ (by decide)).trans one)
    (N:ℝ) (groupScale b) (by exact_mod_cast n2) tp prec ((fr.reg _ (by decide)).trans scale) z poles
    (trueComplexProduct a w mat) (componentValue a w mat) nz spacing
    (fun i hi=>supplied_group_row scene.parameters original fr ct words i hi)
  obtain ⟨ff,fl⟩:=hybrid_scan_ports scan
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex h scan,halted_sequence _ _ _ done,by omega,ff.trans ct,fl.trans ((fr.ix _ (by decide)).trans scene.parameters.height),?_,?_⟩
  · intro i hi
    simpa only [sweepOutput,ct,relocateState] using outputs i hi
  · intro x hx;exact (oldMem x (hx.trans_le fr.frontier)).trans (fr.old x hx)
end NLARootBatch.Packed
end
