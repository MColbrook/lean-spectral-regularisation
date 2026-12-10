module

public import SpectralRegularisation.Implementation.RootBatchReferenceGeneratedAxisPathWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver

def axisUsed : List ℕ:=[31,180012,181220,183048,190300,190301,190305,190306,190310]
structure FramedAxisPath (x:ℝ) (B:ℕ) (a:MachineState) (N j:ℕ) (s:MachineState):Prop
    extends AxisPathState x B a.memory j s where
  front:s.indices 31=B+N
  indexFrame:∀ k,k∉axisUsed → s.indices k=a.indices k
  realFrame:∀ k,k<190301 ∨ 190305<k → s.registers k=a.registers k
theorem axis_path_frame_step (x:ℝ) (B N:ℕ) (a:MachineState):
    StepContract axisPathBody N (FramedAxisPath x B a N) (fun _=>12):=by
  intro j more s atJ data
  have ready:=data.toAxisPathState
  obtain ⟨store,hs⟩:=store_axis_key s atJ.pc
  let d:={axisKeyStored s with pc:=0}
  have ptr:d.indices 190305=B:=by simpa [d,axisKeyStored,Function.update_apply] using ready.baseWord
  have key:(d.indices 190300:ℤ)=axisKey (cellWidth j) x:=by simpa [d,axisKeyStored,Function.update_apply] using ready.key
  have rpoint:d.registers 190300=x:=by simpa [d,axisKeyStored,Function.update_apply] using ready.point
  have rwid:d.registers 190302=cellWidth j:=by simpa [d,axisKeyStored,Function.update_apply] using ready.width
  have rmid:d.registers 190301=axisCenter (cellWidth j) (axisKey (cellWidth j) x):=by simpa [d,axisKeyStored,Function.update_apply] using ready.center
  obtain ⟨f,ex,hf,code,mid,w,pnt,mem,ix,rx⟩:=actual_axis_child d rfl x (cellWidth j) (cell_width_positive j) rpoint rwid rmid key
  let g:=relocateState storeAxisKey.length f
  have outCurr(s0:ℕ)(notKey:s0≠190300)(notDigit:s0≠190301)(notAddr:s0≠190306):g.indices s0=s.indices s0:=by
    change f.indices s0=s.indices s0;rw [ix s0 notKey notDigit];simp [d,axisKeyStored,Function.update_apply,notAddr]
  have stored:g.memory=Function.update s.memory (B+j) (s.indices 190300:ℝ):=by
    change f.memory=_;rw [mem];simp only [d,axisKeyStored,ready.baseWord,atJ.number]
  refine ⟨12,g,execute_sequence _ _ _ _ _ _ _ store hs ex,halted_sequence _ _ _ hf,
    (outCurr _ (by decide) (by decide) (by decide)).trans atJ.number,(outCurr _ (by decide) (by decide) (by decide)).trans atJ.count,
    (outCurr _ (by decide) (by decide) (by decide)).trans atJ.one,?_,le_rfl⟩
  constructor
  · refine ⟨pnt,?_,?_,?_,?_,?_,?_⟩
    · rw [cell_width_split];exact w
    · rw [cell_width_split];exact mid
    · rw [cell_width_split];change ((afterGroup g).indices 190300:ℤ)=_
      rw [after_group_index_frame _ _ (by decide)];exact code
    · exact (after_group_index_frame _ _ (by decide)).trans ((outCurr _ (by decide) (by decide) (by decide)).trans ready.baseWord)
    · intro i inside;change g.memory (B+i)=_;rw [stored]
      rcases Nat.eq_or_lt_of_le (show i≤j by omega) with rfl|lt
      · simp only [Function.update_self];exact_mod_cast ready.key
      · rw [Function.update_of_ne (show B+i≠B+j by omega)];exact ready.past i lt
    · intro z outside;change g.memory z=_;rw [stored,Function.update_of_ne (show z≠B+j by omega)]
      exact ready.other z (by omega)
  · change (afterGroup g).indices 31=_
    rw [after_group_index_frame _ _ (by decide),outCurr _ (by decide) (by decide) (by decide)]
    exact data.front
  · intro k hk
    rw [after_group_index_frame _ _ (by intro h;subst k;exact hk (by decide))]
    rw [outCurr k (by intro h;subst k;exact hk (by decide)) (by intro h;subst k;exact hk (by decide))
      (by intro h;subst k;exact hk (by decide))]
    exact data.indexFrame k hk
  · intro k outside
    change f.registers k=a.registers k
    rw [rx k (by omega)]
    have away:k≠190305:=by omega
    change Function.update s.registers 190305 (s.indices 190300:ℝ) k=_
    rw [Function.update_of_ne away];exact data.realFrame k outside
end NLARootBatch.MomentGeometry
end
