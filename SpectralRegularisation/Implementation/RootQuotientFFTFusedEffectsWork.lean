module

public import SpectralRegularisation.Implementation.RootQuotientFFTFusedPhasesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootQuotientFFTFusedButterfly
open DeterministicSpectralRegularisation NLARootQuotientFFTSignedRotation

def writeOutputs (memory : ℕ→ℝ) (C E j : ℕ) (p q : ℂ) : ℕ→ℝ :=
  Function.update (Function.update (Function.update (Function.update memory
    (C+2*j) p.re) (C+2*j+1) p.im) (E+2*j) q.re) (E+2*j+1) q.im

theorem body_indices_frame (s : MachineState) (r : ℕ)
    (hr : r < 62006 ∨ 62015 ≤ r) :
    (bodyResult s).indices r=s.indices r := by
  simp [bodyResult,advanced,stored,arithmetic,signed,loaded,addressed,selected,
    Function.update_of_ne (by omega : r≠62006),
    Function.update_of_ne (by omega : r≠62009),
    Function.update_of_ne (by omega : r≠62010),
    Function.update_of_ne (by omega : r≠62011),
    Function.update_of_ne (by omega : r≠62012),
    Function.update_of_ne (by omega : r≠62013),
    Function.update_of_ne (by omega : r≠62014)]

theorem body_registers_frame (s : MachineState) (r : ℕ) (hr : 8 ≤ r) :
    (bodyResult s).registers r=s.registers r := by
  by_cases h : s.indices 62006 < s.indices 62001 <;>
    simp [bodyResult,advanced,stored,arithmetic,signed,loaded,addressed,selected,h,
      Function.update_of_ne (by omega : r≠0),
      Function.update_of_ne (by omega : r≠1),
      Function.update_of_ne (by omega : r≠2),
      Function.update_of_ne (by omega : r≠3),
      Function.update_of_ne (by omega : r≠4),
      Function.update_of_ne (by omega : r≠5),
      Function.update_of_ne (by omega : r≠6),
      Function.update_of_ne (by omega : r≠7)]

theorem body_counter (s : MachineState) :
    (bodyResult s).indices 62006=s.indices 62006+s.indices 62007 := by
  simp [bodyResult,advanced,stored,arithmetic,signed,loaded,addressed,selected]

theorem body_one (s : MachineState) :
    (bodyResult s).indices 62007=s.indices 62007 := by
  simp [bodyResult,advanced,stored,arithmetic,signed,loaded,addressed,selected]

theorem body_two (s : MachineState) :
    (bodyResult s).indices 62008=s.indices 62008 := by
  simp [bodyResult,advanced,stored,arithmetic,signed,loaded,addressed,selected]

theorem body_memory_formula (D shift A B C E j : ℕ) (s : MachineState)
    (hs : InputData D shift A B C E s) (hj : s.indices 62006=j)
    (h1 : s.indices 62007=1) (h2 : s.indices 62008=2)
    (h0 : s.registers 9=0) :
    (bodyResult s).memory=writeOutputs s.memory C E j
      (complexAt s.memory A j+rotate D shift (complexAt s.memory B) j)
      (complexAt s.memory A j-rotate D shift (complexAt s.memory B) j) := by
  by_cases h : j < shift
  · simp [bodyResult,advanced,stored,arithmetic,signed,loaded,addressed,selected,
      writeOutputs,complexAt,rotate,hs.count,hs.shiftWord,hs.left,hs.right,
      hs.plus,hs.minus,hj,h1,h2,h0,h,Nat.not_le.mpr h,Nat.mul_comm]
  · simp [bodyResult,advanced,stored,arithmetic,signed,loaded,addressed,selected,
      writeOutputs,complexAt,rotate,hs.count,hs.shiftWord,hs.left,hs.right,
      hs.plus,hs.minus,hj,h1,h2,h0,h,Nat.le_of_not_gt h,Nat.mul_comm]

theorem inputData_of_frame (D shift A B C E : ℕ) (initial s : MachineState)
    (h : InputData D shift A B C E initial)
    (hf : ∀r,r < 62006 → s.indices r=initial.indices r) :
    InputData D shift A B C E s := by
  exact ⟨(hf _ (by decide)).trans h.count,
    (hf _ (by decide)).trans h.shiftWord,(hf _ (by decide)).trans h.left,
    (hf _ (by decide)).trans h.right,(hf _ (by decide)).trans h.plus,
    (hf _ (by decide)).trans h.minus,h.shiftBound,h.ac,h.ae,h.bc,h.be,h.ce⟩

theorem span_point_outside (D A C j bit : ℕ) (h : disjointSpan D A C)
    (hj : j < D) (hb : bit < 2) :
    A+2*j+bit < C ∨ C+2*D ≤ A+2*j+bit := by
  rcases h with h|h <;> omega

theorem writeOutputs_outside (memory : ℕ→ℝ) (D C E j : ℕ) (p q : ℂ)
    (hj : j < D) (x : ℕ)
    (hC : x < C ∨ C+2*D ≤ x) (hE : x < E ∨ E+2*D ≤ x) :
    writeOutputs memory C E j p q x=memory x := by
  simp [writeOutputs,
    Function.update_of_ne (by omega : x≠C+2*j),
    Function.update_of_ne (by omega : x≠C+2*j+1),
    Function.update_of_ne (by omega : x≠E+2*j),
    Function.update_of_ne (by omega : x≠E+2*j+1)]

theorem writeOutputs_plus (memory : ℕ→ℝ) (D C E j : ℕ) (p q : ℂ)
    (hj : j < D) (hce : disjointSpan D C E) :
    complexAt (writeOutputs memory C E j p q) C j=p := by
  apply Complex.ext <;>
    simp [complexAt,writeOutputs,
      Function.update_of_ne (by rcases hce with h|h <;> omega : C+2*j≠E+2*j),
      Function.update_of_ne (by rcases hce with h|h <;> omega : C+2*j≠E+2*j+1),
      Function.update_of_ne (by rcases hce with h|h <;> omega : C+2*j+1≠E+2*j),
      Function.update_of_ne (by rcases hce with h|h <;> omega : C+2*j+1≠E+2*j+1)]

theorem writeOutputs_minus (memory : ℕ→ℝ) (D C E j : ℕ) (p q : ℂ)
    (hj : j < D) (hce : disjointSpan D C E) :
    complexAt (writeOutputs memory C E j p q) E j=q := by
  apply Complex.ext <;> simp [complexAt,writeOutputs]

theorem writeOutputs_previous (memory : ℕ→ℝ) (D C E i j : ℕ) (p q : ℂ)
    (hij : j < i) (hi : i < D) (hce : disjointSpan D C E) :
    complexAt (writeOutputs memory C E i p q) C j=complexAt memory C j ∧
    complexAt (writeOutputs memory C E i p q) E j=complexAt memory E j := by
  have hs : ∀bit,bit < 2 → ∀base,base=C ∨ base=E →
      writeOutputs memory C E i p q (base+2*j+bit)=memory (base+2*j+bit) := by
    intro bit hb base hbase
    simp [writeOutputs,
      Function.update_of_ne (by rcases hbase with hb'|hb' <;> rcases hce with h|h <;> omega : base+2*j+bit≠C+2*i),
      Function.update_of_ne (by rcases hbase with hb'|hb' <;> rcases hce with h|h <;> omega : base+2*j+bit≠C+2*i+1),
      Function.update_of_ne (by rcases hbase with hb'|hb' <;> rcases hce with h|h <;> omega : base+2*j+bit≠E+2*i),
      Function.update_of_ne (by rcases hbase with hb'|hb' <;> rcases hce with h|h <;> omega : base+2*j+bit≠E+2*i+1)]
  constructor
  · apply Complex.ext
    · simpa [complexAt] using hs 0 (by decide) C (Or.inl rfl)
    · simpa [complexAt] using hs 1 (by decide) C (Or.inl rfl)
  · apply Complex.ext
    · simpa [complexAt] using hs 0 (by decide) E (Or.inr rfl)
    · simpa [complexAt] using hs 1 (by decide) E (Or.inr rfl)

end NLARootQuotientFFTFusedButterfly
end
