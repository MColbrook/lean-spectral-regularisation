module

public import SpectralRegularisation.Implementation.ScalarCauchyExternalNodeTableWork
public import SpectralRegularisation.Implementation.ScalarCauchyExternalNodesAlgebraWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAScalarCauchyExternalNodes
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem range_injective (count : ℕ) : Set.InjOn (point count) (Finset.range count) := by
  intro i hi j hj heq
  have hc : 0<count:=by have h:=Finset.mem_range.mp hi;omega
  exact point_injective count hc heq

theorem nodeProgram_words_correct (count base : ℕ) (s : MachineState)
    (hp : s.pc=0) (hCount : s.indices 0=count) (hBase : s.indices 16=base) :
    ∃ ticks f,execute NLAScalarCauchyExternalNodeTable.nodeProgram ticks s=some f ∧
      Halted NLAScalarCauchyExternalNodeTable.nodeProgram f ∧ f.pc=15 ∧ ticks≤9*count+7 ∧
      (∀ j<count,readComplex f.memory base j=point count j) ∧
      (∀ j<count,∀ z : ℂ,‖z‖≤2 → readComplex f.memory base j≠z) ∧
      (∀ x : ℕ,x<base ∨ base+2*count≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,i≠1 → i≠2 → i≠3 → f.indices i=s.indices i) ∧
      (∀ i : ℕ,4 ≤ i → f.registers i=s.registers i) := by
  obtain ⟨t,f,he,hh,hpf,hw,hm,hi,hr,ht⟩:=
    NLAScalarCauchyExternalNodeTable.nodeProgram_correct count base s hp hCount hBase
  have hWords : ∀ j<count,readComplex f.memory base j=point count j := by
    intro j hj
    apply Complex.ext
    · simpa only [readComplex,point,Complex.ofReal_re] using (hw j hj).1
    · simpa only [readComplex,point,Complex.ofReal_im] using (hw j hj).2
  refine ⟨t,f,he,hh,hpf,ht,hWords,?_,hm,hi,hr⟩
  intro j hj z hz
  rw [hWords j hj]
  exact point_away count j z hz

theorem nodeProgram_words_in_caller (before after : Program) (stop : Instruction) (count base : ℕ) (s : MachineState)
    (hp : s.pc=before.length) (hCount : s.indices 0=count) (hBase : s.indices 16=base) :
    ∃ ticks f,execute (embedProgram before NLAScalarCauchyExternalNodeTable.nodeProgram after stop) ticks s=some f ∧
      (embedProgram before NLAScalarCauchyExternalNodeTable.nodeProgram after stop)[f.pc]?=some stop ∧ f.pc=before.length+15 ∧ ticks≤9*count+7 ∧
      (∀ j<count,readComplex f.memory base j=point count j) ∧
      (∀ j<count,∀ z : ℂ,‖z‖≤2 → readComplex f.memory base j≠z) ∧
      (∀ x : ℕ,x<base ∨ base+2*count≤x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,i≠1 → i≠2 → i≠3 → f.indices i=s.indices i) ∧
      (∀ i : ℕ,4 ≤ i → f.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,f,he,hh,hpf,rest⟩:=nodeProgram_words_correct count base initial rfl hCount hBase
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨t,relocateState before.length f,?_,?_,?_,rest⟩
  · simpa only [hstart] using embedProgram_execute before NLAScalarCauchyExternalNodeTable.nodeProgram after stop t initial f he
  · exact embedProgram_halt_target before NLAScalarCauchyExternalNodeTable.nodeProgram after stop f hh
  · simp only [relocateState,hpf]

end NLAScalarCauchyExternalNodes
