module

public import SpectralRegularisation.Implementation.QuotientProductShapeCachedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductShapeEffects
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootFFTIndexPrimitives
open NLAQuotientProductShapeProgram NLAQuotientProductShapeCalls NLAQuotientProductShapeCached

structure Effect (s u : MachineState) : Prop where
  memory_eq : u.memory=s.memory
  reals_eq : u.registers=s.registers
  indexFrame : ∀i,Protected i → u.indices i=s.indices i

theorem effect_trans (a b c : MachineState) (hab : Effect a b) (hbc : Effect b c) : Effect a c := by
  exact ⟨hbc.memory_eq.trans hab.memory_eq,hbc.reals_eq.trans hab.reals_eq,
    fun i hi=>(hbc.indexFrame i hi).trans (hab.indexFrame i hi)⟩

theorem prepared_effect (b next : ℕ) (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=countAssignments ∨ xs=halfAssignments ∨
      xs=blockAssignments ∨ xs=layoutAssignments) (s : MachineState) :
    Effect s (prepared b next xs s) := by
  refine ⟨prepared_memory b next xs s,prepared_reals b next xs s,?_⟩
  intro i hi
  rw [prepared_indices]
  exact assignments_frame xs hx s i hi

theorem power_call (b next exponent : ℕ) (hb : b<10)
    (hBlock : block b=call b next powerProgram) (s : MachineState)
    (hp : s.pc=address b) (hn : s.indices 62300=exponent) :
    ∃u,execute shapeProgram (3*exponent+6) s=some u ∧ u.pc=address next ∧
      u.indices 62301=2^exponent ∧ Effect s u ∧
      (∀i,64000 ≤ i → u.indices i=s.indices i) := by
  obtain ⟨z,he,hh,_hzpc,hv,_hc,hm,hr,hi⟩:=powerProgram_correct {s with pc:=0} rfl
  rw [show ({s with pc:=0}:MachineState).indices 62300=exponent from hn] at he hv
  let u:=callResult b next z
  refine ⟨u,?_,rfl,hv,?_,?_⟩
  · have ht : 3*exponent+6=(3*exponent+5)+1 := by omega
    rw [ht]
    exact execute_call b next powerProgram hb hBlock s z hp _ he hh
  · exact ⟨hm,hr,fun i h=>(hi i (Or.inr (by have := h.1;omega)))⟩
  · intro i hii
    exact hi i (Or.inr (by omega))

theorem half_call (b next n : ℕ) (hb : b<10)
    (hBlock : block b=call b next halvingProgram) (s : MachineState)
    (hp : s.pc=address b) (hn : s.indices 62200=n) :
    ∃u,execute shapeProgram (3*(n/2)+7) s=some u ∧ u.pc=address next ∧
      u.indices 62201=n/2 ∧ u.indices 62202=n%2 ∧ Effect s u ∧
      (∀i,64000 ≤ i → u.indices i=s.indices i) := by
  obtain ⟨z,he,hh,_hzpc,hq,hv,hm,hr,hi⟩:=halvingProgram_correct {s with pc:=0} rfl
  rw [show ({s with pc:=0}:MachineState).indices 62200=n from hn] at he hq hv
  let u:=callResult b next z
  refine ⟨u,?_,rfl,hq,hv,?_,?_⟩
  · have ht : 3*(n/2)+7=(3*(n/2)+6)+1 := by omega
    rw [ht]
    exact execute_call b next halvingProgram hb hBlock s z hp _ he hh
  · exact ⟨hm,hr,fun i h=>(hi i (Or.inr (by have := h.1;omega)))⟩
  · intro i hii
    exact hi i (Or.inr (by omega))

end NLAQuotientProductShapeEffects
