module

public import SpectralRegularisation.Implementation.RootAssemblyMixedReferenceGuardWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation

/-- A terminal batch may take no steps and incur both discriminant losses.
Continuing rounds instead pay for their whole executed body out of their
actual potential increase. This charges one terminal surcharge over the
whole alternating reference loop. -/
theorem priced_outer_execution (body : Program) (I Out : MachineState → Prop) (phi : MachineState → ℝ)
    (upper rate finalBill : ℝ) (hRate : 0≤rate) (hFinal : 0≤finalBill)
    (bound : ∀ a, I a → phi a<upper)
    (exit : ∀ a, I a → (a.indices 114016=0 ∨ 3≤a.indices 114016) → Out (frame a (finish body)))
    (advance : ∀ a, I a → (a.indices 114016=1 ∨ a.indices 114016=2) →
      ∃ t f, execute body t (frame a 0)=some f ∧ Halted body f ∧
        ((I f ∧ phi a+1≤phi f ∧ (t:ℝ)+5≤rate*(phi f-phi a)) ∨
        ((f.indices 114016=0 ∨ 3≤f.indices 114016) ∧ Out (frame f (finish body)) ∧ phi f<upper ∧
          (t:ℝ)+5≤finalBill+rate*(phi f-phi a+2))))
    (fuel : ℕ) (s : MachineState) (credit : upper≤phi s+(fuel:ℝ)) (live : I s) :
    ∃ t f, execute (code body) t {s with pc:=0}=some f ∧ Halted (code body) f ∧ Out f ∧
      (t:ℝ)≤rate*(upper-phi s+2)+finalBill+4 := by
  induction fuel generalizing s with
  | zero => have := bound s live; simp only [Nat.cast_zero,add_zero] at credit;linarith
  | succ fuel ih =>
    by_cases stop : s.indices 114016=0 ∨ 3≤s.indices 114016
    · obtain ⟨t,ct,ex,h⟩ := stopped_guard body s stop
      have small : (t:ℝ)≤4 := by exact_mod_cast ct
      have positive : 0≤upper-phi s+2 := by have := bound s live;linarith
      exact ⟨t,_,ex,h,exit s live stop,by linarith only [small,hFinal,mul_nonneg hRate positive]⟩
    · have go : s.indices 114016=1 ∨ s.indices 114016=2 := by omega
      obtain ⟨t,f,ex,h,next⟩ := advance s live go
      have start := positive_round go ex h
      rcases next with ⟨keep,gain,price⟩|⟨stopF,done,feasible,price⟩
      · have room : upper≤phi f+(fuel:ℝ) := by push_cast at credit;linarith only [credit,gain]
        obtain ⟨u,g,more,endG,answer,cost⟩ := ih f room keep
        refine ⟨(4+t+1)+u,g,?_,endG,answer,?_⟩
        · rw [execute_add,start,Option.bind_some,more]
        · push_cast
          linarith only [price,cost]
      · obtain ⟨u,hu,more,endG⟩ := stopped_guard body f stopF
        have small : (u:ℝ)≤4 := by exact_mod_cast hu
        have rebate := mul_le_mul_of_nonneg_left feasible.le hRate
        refine ⟨(4+t+1)+u,_,?_,endG,done,?_⟩
        · rw [execute_add,start,Option.bind_some,more]
        · push_cast
          linarith only [price,small,rebate]
end NLARootBatch.MixedReference
end
