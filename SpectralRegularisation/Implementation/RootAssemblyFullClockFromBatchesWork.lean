module

public import SpectralRegularisation.Implementation.RootAssemblyCompactedPaidRootReturnWork
public import SpectralRegularisation.Implementation.RootAssemblySmallAndChosenRootPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootDepthZero
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootDepthTwo NLARootDepthOne
  NLARootAssemblyPrivateDescent NLAIndividualReferenceSelector NLARootCubicMainLogRate
open scoped Matrix.Norms.L2Operator

def PricedRootBatchCompletion (pilot batch:Program) (Z:ℝ):Prop :=
  ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
  ∀ (t:ℕ) (raw:MachineState),execute pilot t (initialState n A δ)=some raw → Halted pilot raw →
    raw.indices 114016=2 → ∃ (u:ℕ) (f:MachineState),execute batch u (initialState n A δ)=some f ∧ Halted batch f ∧
      CorrectOutput A δ rootConstant (decodeOutput n f.memory) ∧ (u:ℝ)≤Z*ordinaryRate n δ

/-- Both remaining operational hypotheses are restricted to a real observed
low-weight batch exit at the specified depth. Given those completions, one
fixed program handles every original input with the full seven clauses and
the absolute cubic-logarithmic clock. -/
theorem full_output_and_clock_from_batch_completions :
    ∃ middlePilot:Program,∀ (middleBatch:Program) (Z:ℝ),0≤Z → PricedMiddleBatchCompletion middlePilot middleBatch Z →
    ∃ rootPilot:Program,∀ (rootBatch:Program) (W:ℝ),0≤W → PricedRootBatchCompletion rootPilot rootBatch W →
    ∃ (code:Program) (K:ℝ),0<K ∧ ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
      ∃ (ticks:ℕ) (f:MachineState),execute code ticks (initialState n A δ)=some f ∧ Halted code f ∧
        CorrectOutput A δ rootConstant (decodeOutput n f.memory) ∧ (ticks:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12:=by
  obtain ⟨q,R,sch,C,hq,_,_,_,adopt⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨early,Y,hY,term⟩:=positive_quartic_solver sch hq be adopt
  obtain ⟨middlePilot,middleGenerator⟩:=priced_middle_of_batch_completion sch hq be adopt
  refine ⟨middlePilot,?_⟩
  intro middleBatch Z hZ middleWorks
  obtain ⟨middle,U,hU,middleSolver⟩:=middleGenerator middleBatch Z hZ middleWorks
  obtain ⟨pilot,ret,J,V,hJ,hV,all⟩:=root_compacted_retained_with_price sch hq be adopt middle hU middleSolver
  refine ⟨pilot,?_⟩
  intro batch W hW complete
  let largeCode:=choosePublic pilot 114016 batch ret
  let K:=max (smallRootPrice Y) (chosenRootPrice J (max V W))
  have hS:0<smallRootPrice Y:=by
    unfold smallRootPrice
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    positivity
  refine ⟨NLARootAssemblyThresholdFork.branch (2^20) early largeCode,K,hS.trans_le (le_max_left _ _),?_⟩
  intro n A δ ord normA pos half
  have upper:δ≤1:=by linarith only [half]
  have unit:0≤ordinaryRate n δ:=by unfold ordinaryRate;positivity
  by_cases small:n<2^20
  · obtain ⟨u,out,ex,hh,paid,data,post⟩:=term n A δ (by omega) normA pos half
    have run:=NLARootAssemblyThresholdFork.for_small (2^20) early largeCode (s:=initialState n A δ) rfl
      (by simpa [initialState] using small) (by simp [initialState]) ex hh
    have ok:=correct_coefficient pos (le_max_left ((2:ℝ)^100) threeStageConstant) (post.2 ord).1
    have bill: (↑(3+u:ℕ):ℝ)≤K*ordinaryRate n δ:=(small_root_price ord small pos upper hY.le paid).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) unit)
    exact ⟨_,_,run.1,run.2,ok,by simpa only [ordinaryRate,←mul_assoc] using bill⟩
  · have large:2^20≤n:=Nat.le_of_not_gt small
    obtain ⟨t,raw,r,ep,hp,nw,pilotCost,kind,done⟩:=all n A δ large normA pos half
    have chosen:∃ u out,execute (if 0<raw.indices 114016 then batch else ret) u (initialState n A δ)=some out ∧
        Halted (if 0<raw.indices 114016 then batch else ret) out ∧ CorrectOutput A δ rootConstant (decodeOutput n out.memory) ∧
        (u:ℝ)≤max V W*ordinaryRate n δ:=by
      rcases kind with ⟨zero,_⟩|⟨two,_,_⟩
      · obtain ⟨u,f,e,h,ok,price⟩:=done zero
        simp only [zero,lt_self_iff_false,ite_false]
        exact ⟨u,f,e,h,ok,price.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) unit)⟩
      · have go:0<raw.indices 114016:=by omega
        simp only [go,ite_true]
        obtain ⟨u,f,e,h,ok,price⟩:=complete n A δ large normA pos half t raw ep hp two
        exact ⟨u,f,e,h,ok,price.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) unit)⟩
    obtain ⟨u,out,eo,ho,ok,price⟩:=chosen
    obtain ⟨g,eg,hg,same⟩:=choose_public_run (flag:=114016) A δ pilot batch ret raw out ep hp nw eo ho
    have run:=NLARootAssemblyThresholdFork.for_large (2^20) early largeCode (s:=initialState n A δ) rfl
      (by simpa [initialState] using large) (by simp [initialState]) eg hg
    have bill: (↑(3+publicChoiceTicks n t u:ℕ):ℝ)≤K*ordinaryRate n δ:=(chosen_root_price ord pos upper pilotCost price).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) unit)
    exact ⟨_,_,run.1,run.2,same.symm ▸ ok,by simpa only [ordinaryRate,←mul_assoc] using bill⟩
end NLARootDepthZero
end
