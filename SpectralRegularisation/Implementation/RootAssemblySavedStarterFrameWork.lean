module

public import SpectralRegularisation.Implementation.RootAssemblyCurrentStarterExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootOldPoleInitialRuntime NLARootIndividualReference NLARootLocalStagePotential
def sourcePorts:List ℕ:=[120001,120002,120003,120004,118000,114004,114016,91010]
theorem saved_source_frame {p:Parameters} {s a f:MachineState} {q R:ℕ} (result:Result q R (starterInput s) a)
    (ctl:RoundControls p s) (mem:f.memory=a.memory) (reg:f.registers=a.registers)
    (ix:∀ k,k∉[181215,181210,181211,181212,181213] → f.indices k=a.indices k):
    f.indices 0=s.indices 0 ∧ s.indices 31≤f.indices 31 ∧ (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
    (∀ k,k∈sourcePorts → f.indices k=s.indices k) ∧ RoundControls p f:=by
  obtain ⟨_,_,_,_,dim,front,_,regs,mem0,incoming⟩:=starter_routing s
  have high(k:ℕ)(hk:k∈sourcePorts):f.indices k=s.indices k:=by
    have rules:90000≤k ∧ (k<104000 ∨ 105000≤k) ∧ (k<106000 ∨ 107000≤k) ∧ (k<107600 ∨ 107700≤k) ∧
        (k<91092 ∨ 91097≤k) ∧ k∉[181215,181210,181211,181212,181213] ∧ k∉[181219,91086,91088,91089,91081]:=by
      simp [sourcePorts] at hk;rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (ix _ rules.2.2.2.2.2.1).trans ((result.high_indices k rules.1 rules.2.1 rules.2.2.1 rules.2.2.2.1 rules.2.2.2.2.1).trans (incoming _ rules.2.2.2.2.2.2))
  have hreg(k:ℕ)(lo:79≤k)(ok:k<106000 ∨ 107000≤k):f.registers k=s.registers k:=by
    rw [reg,result.reals k lo ok,regs]
  refine ⟨(ix _ (by decide)).trans (result.dimension.trans dim),?_,?_,high,
    ⟨(high _ (by decide)).trans ctl.level,?_,(hreg _ (by decide) (by decide)).trans ctl.delta,
     (hreg _ (by decide) (by decide)).trans ctl.scanRadius,(hreg _ (by decide) (by decide)).trans ctl.threshold,
     (high _ (by decide)).trans ctl.allowance⟩⟩
  · rw [ix 31 (by decide),result.frontier,←front]
    unfold arenaEnd
    omega
  · intro x hx
    rw [mem,result.memory _ (Or.inl (front ▸ hx)),mem0]
  · rw [reg,result.incoming_radius,regs,ctl.radius]
end NLARootBatch.ReferenceStarter
end
