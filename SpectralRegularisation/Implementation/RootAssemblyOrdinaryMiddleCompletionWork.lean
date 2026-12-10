module

public import SpectralRegularisation.Implementation.RootAssemblySingleDepthOneRetainedWork
public import SpectralRegularisation.Implementation.RootAssemblyOrderThresholdWork
public import SpectralRegularisation.Implementation.RootAssemblyUnconditionalTerminalSolverWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootDepthTwo
  NLARootAssemblyPrivateDescent NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator

def LargeAnswer (n:ℕ) (A:CMatrix n) (δ:ℝ) (o:Output n):Prop :=
  MiddleEmpty n A δ o ∨ MiddlePositive n A δ o

/-- The remaining batch obligation starts on the same input and pilot flag.
Its result must realize the same two quantitative return possibilities. -/
def MiddleBatchCompletion (pilot batch:Program):Prop :=
  ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
  ∀ (tp:ℕ) (raw:MachineState),execute pilot tp (initialState n A δ)=some raw → Halted pilot raw →
    raw.indices 114016=2 → ∃ (ticks:ℕ) (f:MachineState),
    execute batch ticks (initialState n A δ)=some f ∧ Halted batch f ∧
    ChildOutput A δ (decodeOutput n f.memory) ∧ LargeAnswer n A δ (decodeOutput n f.memory)

/-- For every supplied completion of the live weight-deficient branch,
one fixed middle program handles scalar, early terminal, all-retained,
positive-recursive, and batch cases on actual ordinary inputs. -/
theorem middle_program_of_batch_completion :
    ∃ pilot:Program,∀ batch:Program, MiddleBatchCompletion pilot batch →
    ∃ middle:Program,∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),0<n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (ticks:ℕ) (f:MachineState),execute middle ticks (initialState n A δ)=some f ∧ Halted middle f ∧
      ChildOutput A δ (decodeOutput n f.memory) ∧
      (n<2^20 → Post n A δ (decodeOutput n f.memory)) ∧
      (2^20≤n → LargeAnswer n A δ (decodeOutput n f.memory)):=by
  obtain ⟨pilot,ret,all⟩:=single_depth_one_retained_return
  obtain ⟨q,R,be,C,early,K,D,hK,hD,term⟩:=exists_positive_terminal_solver
  refine ⟨pilot,?_⟩
  intro batch complete
  let big:=choosePublic pilot 114016 batch ret
  refine ⟨NLARootAssemblyThresholdFork.branch (2^20) early big,?_⟩
  intro n A δ hn normA pos half
  by_cases small:n<2^20
  · obtain ⟨u,out,ex,hh,_,data,post⟩:=term n A δ hn normA pos half
    have run:=NLARootAssemblyThresholdFork.for_small (2^20) early big (s:=initialState n A δ) rfl
      (by simpa [initialState] using small) (by simp [initialState]) ex hh
    exact ⟨_,_,run.1,run.2,data,fun _=>post,fun h=>False.elim (Nat.not_le_of_lt small h)⟩
  · have large:2^20≤n:=Nat.le_of_not_gt small
    obtain ⟨tp,raw,r,ep,hp,dim,kind,done⟩:=all n A δ large normA pos half
    have chosen:∃ u out,execute (if 0<raw.indices 114016 then batch else ret) u (initialState n A δ)=some out ∧
        Halted (if 0<raw.indices 114016 then batch else ret) out ∧
        ChildOutput A δ (decodeOutput n out.memory) ∧ LargeAnswer n A δ (decodeOutput n out.memory):=by
      rcases kind with ⟨zero,_⟩|⟨two,_,_⟩
      · obtain ⟨tc,out,ec,hc,data,no,yes⟩:=done zero
        simp only [zero,lt_self_iff_false,ite_false]
        refine ⟨_,out,ec,hc,data,?_⟩
        by_cases more:0<raw.indices 114013
        · exact Or.inr (yes more)
        · exact Or.inl (no (by omega))
      · have go:0<raw.indices 114016:=by omega
        simp only [go,ite_true]
        exact complete n A δ large normA pos half tp raw ep hp two
    obtain ⟨u,out,eo,ho,data,post⟩:=chosen
    obtain ⟨g,eg,hg,same⟩:=choose_public_run (flag:=114016) A δ pilot batch ret raw out ep hp dim eo ho
    have run:=NLARootAssemblyThresholdFork.for_large (2^20) early big (s:=initialState n A δ) rfl
      (by simpa [initialState] using large) (by simp [initialState]) eg hg
    exact ⟨_,_,run.1,run.2,same.symm ▸ data,fun h=>False.elim (small h),fun _=>same.symm ▸ post⟩
end NLARootDepthOne
end
