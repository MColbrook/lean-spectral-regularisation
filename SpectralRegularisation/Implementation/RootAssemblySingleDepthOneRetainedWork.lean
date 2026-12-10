module

public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryMiddleRetainedWork
public import SpectralRegularisation.Implementation.RootAssemblyBranchFromOriginalInputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootDepthTwo
  NLARootAssemblyPrivateDescent NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator

/-- The candidate for a retained depth-one exit is a single program fixed
before the input. It reads the actual discarded count and executes the empty
or positive return, producing the real public fields on both branches. -/
theorem single_depth_one_retained_return :
    ∃ (pre code:Program),∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (tp:ℕ) (raw r:MachineState),execute pre tp (initialState n A δ)=some raw ∧ Halted pre raw ∧ raw.indices 0=n ∧
      ((raw.indices 114016=0 ∧ raw.indices 114013≤paperM n 1) ∨
       (raw.indices 114016=2 ∧ paperM n 1<raw.indices 114013 ∧ totalWeight r<n)) ∧
      (raw.indices 114016=0 → ∃ (tc:ℕ) (f:MachineState),
        execute code (publicChoiceTicks n tp tc) (initialState n A δ)=some f ∧ Halted code f ∧
        ChildOutput A δ (decodeOutput n f.memory) ∧
        (raw.indices 114013=0 → MiddleEmpty n A δ (decodeOutput n f.memory)) ∧
        (0<raw.indices 114013 → MiddlePositive n A δ (decodeOutput n f.memory))):=by
  obtain ⟨pre,empty,plus,run⟩:=ordinary_depth_one_retained_returns
  refine ⟨pre,choosePublic pre 114013 plus empty,?_⟩
  intro n A δ large normA pos half
  obtain ⟨p,dim,tp,raw,r,dep,pt,ep,hp,nw,kind,zero,nonzero⟩:=run n A δ large normA pos half
  refine ⟨tp,raw,r,ep,hp,nw,kind,?_⟩
  intro returned
  by_cases more:0<raw.indices 114013
  · obtain ⟨tc,last,ec,hc,sys,post⟩:=nonzero returned more
    have cond:(if 0<raw.indices 114013 then plus else empty)=plus:=if_pos more
    obtain ⟨f,ef,hf,same⟩:=choose_public_run (flag:=114013) A δ pre plus empty raw last ep hp nw
      (by rw [cond];exact ec) (by rw [cond];exact hc)
    exact ⟨tc,f,ef,hf,same.symm ▸ sys,fun h=>by omega,fun _=>same.symm ▸ post⟩
  · have z:raw.indices 114013=0:=by omega
    obtain ⟨tc,last,ec,hc,ok,mass,gap⟩:=zero returned z
    have cond:(if 0<raw.indices 114013 then plus else empty)=empty:=if_neg more
    obtain ⟨f,ef,hf,same⟩:=choose_public_run (flag:=114013) A δ pre plus empty raw last ep hp nw
      (by rw [cond];exact ec) (by rw [cond];exact hc)
    have post:MiddleEmpty n A δ (decodeOutput n last.memory):=⟨p,dim,dep,pt,⟨by rw [dep],by rwa [dim]⟩,ok,mass,gap⟩
    exact ⟨tc,f,ef,hf,same.symm ▸ child_output_of_correct ok,fun _=>same.symm ▸ post,fun h=>False.elim (more h)⟩
end NLARootDepthOne
end
