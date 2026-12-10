module

public import SpectralRegularisation.Implementation.RootSeedBasisSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem capture_initialized_layout (s : MachineState) (hL : Layout s) :
    NLARootSeedInitializedMachine.Layout {run captureAssignments s with pc:=0} :=by
  have h0:=capture_low s 0 (by decide)
  have h15:=capture_low s 15 (by decide)
  have h16:=capture_low s 16 (by decide)
  have h17:=capture_low s 17 (by decide)
  have h18:=capture_low s 18 (by decide)
  have h19:=capture_low s 19 (by decide)
  have h20:=capture_low s 20 (by decide)
  have h21:=capture_low s 21 (by decide)
  have h22:=capture_low s 22 (by decide)
  constructor
  · simpa only [h0] using hL.count
  · simpa only [h0,h15,h16] using hL.ah
  · simpa only [h0,h16,h17] using hL.hu
  · simpa only [h0,h17,h18] using hL.uv
  · simpa only [h0,h18,h19] using hL.vk
  · simpa only [h0,h19,h20] using hL.kw
  · simpa only [h0,h20,h21] using hL.wx
  · simpa only [h0,h21,h22] using hL.xy

theorem conjugation_layout (s i : MachineState) (hL : Layout s) :
    NLARootSeedConjugationMachine.Layout (conjugationState s i) :=by
  have hWX:=hL.wx
  have hXY:=hL.xy
  have hYB:=hL.yb
  constructor
  · simpa [conjugationState,Function.update_apply] using hL.hu
  · simpa [conjugationState,Function.update_apply] using hL.uv
  · simpa [conjugationState,Function.update_apply] using hL.vk
  · simpa [conjugationState,Function.update_apply] using hL.kw
  · simp [conjugationState,Function.update_apply]
    omega

theorem Layout.matrix_before_y {s : MachineState} (hL : Layout s) :
    s.indices 18+2*(s.indices 0*s.indices 0) ≤ s.indices 22 :=by
  have hv:=hL.vk
  have hk:=hL.kw
  have hw:=hL.wx
  have hx:=hL.xy
  omega

theorem Layout.matrix_before_c {s : MachineState} (hL : Layout s) :
    ∀base ∈ [s.indices 15,s.indices 16,s.indices 17,s.indices 18,
      s.indices 19,s.indices 20,s.indices 23],
      base+2*(s.indices 0*s.indices 0) ≤ s.indices 24 :=by
  have ha:=hL.ah
  have hh:=hL.hu
  have hu:=hL.uv
  have hv:=hL.vk
  have hk:=hL.kw
  have hw:=hL.wx
  have hx:=hL.xy
  have hy:=hL.yb
  have hb:=hL.bc
  intro base hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem Layout.matrix_separate_y {s : MachineState} (hL : Layout s) :
    ∀base ∈ [s.indices 15,s.indices 16,s.indices 17,s.indices 18,
      s.indices 19,s.indices 20,s.indices 23],
      base+2*(s.indices 0*s.indices 0) ≤ s.indices 22 ∨
        s.indices 22+2*s.indices 0 ≤ base :=by
  have ha:=hL.ah
  have hh:=hL.hu
  have hu:=hL.uv
  have hv:=hL.vk
  have hk:=hL.kw
  have hw:=hL.wx
  have hx:=hL.xy
  have hy:=hL.yb
  intro base hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem Layout.vector_before_c {s : MachineState} (hL : Layout s) :
    s.indices 21+2*s.indices 0 ≤ s.indices 24 ∧
      s.indices 22+2*s.indices 0 ≤ s.indices 24 :=by
  have hx:=hL.xy
  have hy:=hL.yb
  have hb:=hL.bc
  omega

theorem framed_read_two (s f : MachineState) (A countA B countB source count : ℕ)
    (hf : ∀addr, (addr < A ∨ A+2*countA ≤ addr) →
      (addr < B ∨ B+2*countB ≤ addr) → f.memory addr=s.memory addr)
    (hA : source+2*count ≤ A ∨ A+2*countA ≤ source)
    (hB : source+2*count ≤ B ∨ B+2*countB ≤ source)
    (i : ℕ) (hi : i < count) :
    NLAPolynomialDegree.readComplex f.memory source i=
      NLAPolynomialDegree.readComplex s.memory source i :=by
  have h0A : source+2*i < A ∨ A+2*countA ≤ source+2*i :=by omega
  have h1A : source+2*i+1 < A ∨ A+2*countA ≤ source+2*i+1 :=by omega
  have h0B : source+2*i < B ∨ B+2*countB ≤ source+2*i :=by omega
  have h1B : source+2*i+1 < B ∨ B+2*countB ≤ source+2*i+1 :=by omega
  simp only [NLAPolynomialDegree.readComplex,hf _ h0A h0B,hf _ h1A h1B]

end NLARootSeedBasisMachine
end
