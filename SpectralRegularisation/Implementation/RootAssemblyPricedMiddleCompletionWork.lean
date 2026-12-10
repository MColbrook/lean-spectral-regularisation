module

public import SpectralRegularisation.Implementation.RootAssemblySmallAndChosenMiddlePriceWork
public import SpectralRegularisation.Implementation.RootAssemblyAllMiddleGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootDepthTwo
  NLARootAssemblyPrivateDescent NLAIndividualReferenceSelector NLARootCubicMainLogRate
open scoped Matrix.Norms.L2Operator

def PricedMiddleBatchCompletion (pilot batch:Program) (Z:ℝ):Prop :=
  ∀ (n:ℕ) (A:CMatrix n) (η:ℝ),2^20≤n → ‖A‖≤1 → 0<η → η<1/2 →
  ∀ (t:ℕ) (raw:MachineState),execute pilot t (initialState n A η)=some raw → Halted pilot raw →
    raw.indices 114016=2 → ∃ (u:ℕ) (f:MachineState),execute batch u (initialState n A η)=some f ∧ Halted batch f ∧
      ChildOutput A η (decodeOutput n f.memory) ∧ LargeAnswer n A η (decodeOutput n f.memory) ∧ ParentPrice Z n η u

theorem parent_price_mono {n u:ℕ} {Z V η:ℝ} (le:Z≤V) (paid:ParentPrice Z n η u):ParentPrice V n η u:=by
  intro N δ hn dom first tol pos small
  exact (paid N δ hn dom first tol pos small).trans
    (mul_le_mul_of_nonneg_right le (by unfold ordinaryRate;positivity))

/-- On the remaining live batch-return contract the same fixed middle
program handles every positive order. All input copies, selection tickets,
scalar and terminal calls are charged at any compatible original parent. -/
theorem priced_middle_of_batch_completion {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ pilot:Program,∀ (batch:Program) (Z:ℝ),0≤Z → PricedMiddleBatchCompletion pilot batch Z →
    ∃ (middle:Program) (U:ℝ),0<U ∧ ∀ (n:ℕ) (A:CMatrix n) (η:ℝ),0<n → ‖A‖≤1 → 0<η → η<1/2 →
      ∃ (ticks:ℕ) (f:MachineState),execute middle ticks (initialState n A η)=some f ∧ Halted middle f ∧
        ParentPrice U n η ticks ∧ ChildOutput A η (decodeOutput n f.memory) ∧ MiddleAnswer n A η (decodeOutput n f.memory):=by
  obtain ⟨pilot,ret,J,V,hJ,hV,all⟩:=compacted_middle_return_with_price sch hq be adopt
  obtain ⟨early,K,hK,term⟩:=positive_quartic_solver sch hq be adopt
  refine ⟨pilot,?_⟩
  intro batch Z hZ complete
  let big:=choosePublic pilot 114016 batch ret
  let total:=max (smallMiddlePrice K) (chosenMiddlePrice J (max V Z))
  have hS:0<smallMiddlePrice K:=by
    unfold smallMiddlePrice
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    positivity
  refine ⟨NLARootAssemblyThresholdFork.branch (2^20) early big,total,hS.trans_le (le_max_left _ _),?_⟩
  intro n A η posN normA pos half
  by_cases small:n<2^20
  · obtain ⟨u,out,ex,hh,paid,data,post⟩:=term n A η posN normA pos half
    have run:=NLARootAssemblyThresholdFork.for_small (2^20) early big (s:=initialState n A η) rfl
      (by simpa [initialState] using small) (by simp [initialState]) ex hh
    exact ⟨_,_,run.1,run.2,parent_price_mono (le_max_left _ _) (parent_price_small posN small hK.le paid),
      data,fun _=>post,fun h=>False.elim (Nat.not_le_of_lt small h)⟩
  · have large:2^20≤n:=Nat.le_of_not_gt small
    obtain ⟨tp,raw,r,ep,hp,dim,pilotCost,kind,done⟩:=all n A η large normA pos half
    have selected:∃ u out,execute (if 0<raw.indices 114016 then batch else ret) u (initialState n A η)=some out ∧
        Halted (if 0<raw.indices 114016 then batch else ret) out ∧
        ChildOutput A η (decodeOutput n out.memory) ∧ LargeAnswer n A η (decodeOutput n out.memory) ∧
        ParentPrice (max V Z) n η u:=by
      rcases kind with ⟨zero,_⟩|⟨two,_,_⟩
      · obtain ⟨u,out,e,h,c,m,paid⟩:=done zero
        simp only [zero,lt_self_iff_false,ite_false]
        exact ⟨u,out,e,h,c,m,parent_price_mono (le_max_left _ _) paid⟩
      · have go:0<raw.indices 114016:=by omega
        simp only [go,ite_true]
        obtain ⟨u,out,e,h,c,m,paid⟩:=complete n A η large normA pos half tp raw ep hp two
        exact ⟨u,out,e,h,c,m,parent_price_mono (le_max_right _ _) paid⟩
    obtain ⟨u,out,eo,ho,data,post,paid⟩:=selected
    obtain ⟨g,eg,hg,same⟩:=choose_public_run (flag:=114016) A η pilot batch ret raw out ep hp dim eo ho
    have run:=NLARootAssemblyThresholdFork.for_large (2^20) early big (s:=initialState n A η) rfl
      (by simpa [initialState] using large) (by simp [initialState]) eg hg
    refine ⟨_,_,run.1,run.2,parent_price_mono (le_max_right _ _) (parent_price_choose posN hJ.le pilotCost paid),
      same.symm ▸ data,fun h=>False.elim (small h),fun _=>same.symm ▸ post⟩
end NLARootDepthOne
end
