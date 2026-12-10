module

public import SpectralRegularisation.Implementation.RootFFTOverlapPhasesWork
public import SpectralRegularisation.Implementation.RootFFTOverlapDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation NLAToomWeightedAccumulate

theorem header_memory (s : MachineState) : (headerReady s).memory=s.memory := rfl

theorem header_input_frame (s : MachineState) (i : ℕ) (hlo : 65000 ≤ i) (hhi : i ≤ 65003) :
    (headerReady s).indices i=s.indices i := by
  simp [headerReady,headerRealState,headerNatState,
    Function.update_of_ne (by omega : i≠65017),Function.update_of_ne (by omega : i≠65012),
    Function.update_of_ne (by omega : i≠65015),Function.update_of_ne (by omega : i≠65016),
    Function.update_of_ne (by omega : i≠65011),Function.update_of_ne (by omega : i≠65010),
    Function.update_of_ne (by omega : i≠0),Function.update_of_ne (by omega : i≠16)]

theorem header_high (s : MachineState) (i : ℕ) (hi : 65100 ≤ i) :
    (headerReady s).indices i=s.indices i := by
  simp [headerReady,headerRealState,headerNatState,
    Function.update_of_ne (by omega : i≠65017),Function.update_of_ne (by omega : i≠65012),
    Function.update_of_ne (by omega : i≠65015),Function.update_of_ne (by omega : i≠65016),
    Function.update_of_ne (by omega : i≠65011),Function.update_of_ne (by omega : i≠65010),
    Function.update_of_ne (by omega : i≠0),Function.update_of_ne (by omega : i≠16)]

theorem header_reals (s : MachineState) (r : ℕ) (hr : 10 ≤ r) :
    (headerReady s).registers r=s.registers r := by
  simp [headerReady,headerRealState,headerNatState,
    Function.update_of_ne (by omega : r≠8),Function.update_of_ne (by omega : r≠9)]

theorem header_values {L b source output : ℕ} {s : MachineState}
    (h : InputData L b source output s) :
    (headerReady s).indices 65010=0 ∧ (headerReady s).indices 65011=L-1 ∧
    (headerReady s).indices 65012=1 ∧ (headerReady s).indices 65015=4*b ∧
    (headerReady s).indices 65016=2*b ∧ (headerReady s).indices 65017=0 ∧
    (headerReady s).indices 0=L*b ∧ (headerReady s).indices 16=output := by
  simp [headerReady,headerRealState,headerNatState,h.lengthWord,h.blockWord,h.outputWord]
  omega

theorem cache_after_filled_scalar {L b source output : ℕ} {s f : MachineState}
    (h : InputData L b source output s)
    (hi : ∀i,6 ≤ i → f.indices i=(headerReady s).indices i) :
    Cache L b source output 0 (scalarReady f) := by
  have hv:=header_values h
  have hInput : InputData L b source output (scalarReady f) := by
    apply inputData_of_frame _ _ _ _ s _ h
    intro i hlo hhi
    change f.indices i=s.indices i
    exact (hi i (by omega)).trans (header_input_frame s i hlo hhi)
  refine ⟨hInput,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hi _ (by decide)).trans hv.1
  · exact (hi _ (by decide)).trans hv.2.1
  · exact (hi _ (by decide)).trans hv.2.2.1
  · exact (hi _ (by decide)).trans hv.2.2.2.1
  · exact (hi _ (by decide)).trans hv.2.2.2.2.1
  · exact (hi _ (by decide)).trans hv.2.2.2.2.2.1
  · have hl : f.indices 65000=L := hInput.lengthWord
    rw [scalar_value,hl]

theorem scalar_reals (s : MachineState) (r : ℕ) (hr : 10 ≤ r) :
    (scalarReady s).registers r=s.registers r := by
  simp [scalarReady,
    Function.update_of_ne (by omega : r≠0),Function.update_of_ne (by omega : r≠1),
    Function.update_of_ne (by omega : r≠8),Function.update_of_ne (by omega : r≠9)]

theorem initialized_valid {L b source output : ℕ} {s f : MachineState}
    (h : InputData L b source output s)
    (hi : ∀i,6 ≤ i → f.indices i=(headerReady s).indices i)
    (hw : ∀j,j < L*b → complexWord f.memory output j=0)
    (hm : ∀x,x < output ∨ output+2*L*b ≤ x → f.memory x=s.memory x)
    (hn : ∀i,65100 ≤ i → f.indices i=s.indices i)
    (hr : ∀r,10 ≤ r → f.registers r=s.registers r) :
    Valid L b source output s 0 {scalarReady f with pc:=0} := by
  constructor
  · have hc:=cache_after_filled_scalar h hi
    constructor
    · apply inputData_of_frame _ _ _ _ (scalarReady f) _ hc.inputs
      intro i hlo hhi
      rfl
    · exact hc.counter
    · exact hc.limitWord
    · exact hc.oneWord
    · exact hc.sourceStride
    · exact hc.outputStride
    · exact hc.zeroWord
    · exact hc.scalar
  · rfl
  · omega
  · intro j hj
    change complexWord f.memory output j=partialValue L b source s.memory 0 j
    simpa [partialValue] using hw j hj
  · exact hm
  · exact hn
  · intro r hR
    exact (scalar_reals f r hR).trans (hr r hR)

end NLARootFFTOverlapDecoder
end
