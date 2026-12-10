module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureSlabAddressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode
def pairScheduleBase (B T k h j:ℕ):=B+2*((h*k+j)*((T+1)*k))
def pairScheduleEnd (B T k:ℕ):=B+2*(((T+1)*k)*((T+1)*k))
def reservePairSchedule:List Assignment:=[.literal 191529 0,.literal 191528 1,.add 191520 31 191529,.add 191522 190302 191528,
 .mul 191522 191522 190490,.mul 191523 191522 191522,.add 31 31 191523,.add 31 31 191523,.add 191521 31 191529]
def routePairLevels:List Assignment:=[.literal 191529 0,.literal 191528 1,.add 192400 190345 191529,.add 192401 190521 191529,
 .add 192403 190481 191529,.mul 191523 190345 190490,.add 191523 191523 190521,.mul 191523 191523 191522,
 .add 31 191520 191523,.add 31 31 191523,.add 191511 190302 191528,.sub 191511 191511 190345,.literal 191510 0,.literal 190575 0]
def restorePairLevel:List Assignment:=[.literal 191529 0,.add 31 191521 191529,.add 190345 192400 191529]
theorem reserve_pair_schedule(a:MachineState):
  let f:=run reservePairSchedule a
  let B:=a.indices 31
  let T:=a.indices 190302
  let k:=a.indices 190490
  f.indices 191520=B ∧ f.indices 191521=pairScheduleEnd B T k ∧ f.indices 31=pairScheduleEnd B T k ∧ f.indices 191522=(T+1)*k ∧
    ∀ i,i∉[31,191520,191521,191522,191523,191528,191529]→f.indices i=a.indices i:=by
  intro f B T k;refine ⟨?_,?_,?_,?_,?_⟩ <;> first | (intro q h;simp at h;simp [f,reservePairSchedule,run,applyAssignment,value,destination,Function.update_apply,h]) |
    simp [f,B,T,k,pairScheduleEnd,reservePairSchedule,run,applyAssignment,value,destination,two_mul,Nat.add_assoc]
theorem route_pair_levels(a:MachineState):
  let f:=run routePairLevels a

  f.indices 31=a.indices 191520+2*((a.indices 190345*a.indices 190490+a.indices 190521)*a.indices 191522) ∧
    f.indices 192400=a.indices 190345 ∧ f.indices 192401=a.indices 190521 ∧ f.indices 192403=a.indices 190481 ∧
    f.indices 191511=a.indices 190302+1-a.indices 190345 ∧ f.indices 191510=0 ∧ f.indices 190575=0 ∧
    ∀ q,q∉[31,191523,191528,191529,192400,192401,192403,191510,191511,190575] → f.indices q=a.indices q:=by
  intro f;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>first | (intro q h;simp at h;simp [f,routePairLevels,run,applyAssignment,value,destination,Function.update_apply,h]) |
    simp [f,routePairLevels,run,applyAssignment,value,destination,two_mul,Nat.add_assoc]
theorem restore_pair_level(a:MachineState):
  let f:=run restorePairLevel a
  f.indices 31=a.indices 191521 ∧ f.indices 190345=a.indices 192400 ∧
    ∀ q,q∉[31,190345,191529] → f.indices q=a.indices q:=by
  intro f;refine ⟨?_,?_,?_⟩ <;>first | (intro q h;simp at h;simp [f,restorePairLevel,run,applyAssignment,value,destination,Function.update_apply,h]) |
    simp [f,restorePairLevel,run,applyAssignment,value,destination]

theorem pair_schedule_region_before {T k h j h' j' w:ℕ} (B:ℕ) (width:w≤k) (order:h*k+j<h'*k+j'):
    pairScheduleBase B T k h j+2*((T+1-h)*w)≤pairScheduleBase B T k h' j':=by
  have vol:(T+1-h)*w≤(T+1)*k:=Nat.mul_le_mul (Nat.sub_le _ _) width
  have sep:=Nat.mul_le_mul_right ((T+1)*k) order
  change (h*k+j+1)*((T+1)*k)≤(h'*k+j')*((T+1)*k) at sep
  rw [Nat.add_mul,Nat.one_mul] at sep
  unfold pairScheduleBase;omega
end NLARootBatch.MomentGeometry
end
