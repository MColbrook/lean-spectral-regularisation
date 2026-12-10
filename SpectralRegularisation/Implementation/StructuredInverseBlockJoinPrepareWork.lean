module

public import SpectralRegularisation.Implementation.StructuredInverseBlockJoinCopyWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseBlockJoinPrepare
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseBlockJoinProgram NLAStructuredInverseBlockJoinSetup NLAStructuredInverseBlockJoinCopy
  NLAPositiveInverseOperations NLAPositiveInverseLayout NLAMatrixMemoryRefinement

theorem slot_prefix_frame (base n offset : ℕ) (before after : ℕ → ℝ)
    (hm : ∀ x, x < slot base (n+n) offset ∨ slot base (n+n) offset+2*n*n ≤ x → after x = before x) :
    ∀ x, x < base → after x = before x := by
  intro x hx
  exact hm x (Or.inl (hx.trans_le (by simp [slot])))

theorem slot_outer_frame (d : Data) (offset : ℕ) (hoff : offset+2 ≤ 28) (before after : ℕ → ℝ)
    (hm : ∀ x, x < slot d.scratch (d.n+d.n) offset ∨
      slot d.scratch (d.n+d.n) offset+2*d.n*d.n ≤ x → after x = before x) :
    ∀ x, x < d.scratch ∨ workspaceEnd d ≤ x → after x = before x := by
  intro x hx
  rcases hx with hx|hx
  · exact slot_prefix_frame d.scratch d.n offset before after hm x hx
  · apply hm x
    right
    exact (slot_gap d.scratch (d.n+d.n) d.n offset 28 (by omega) hoff).trans hx

theorem prepare_trace (d : Data) (s : MachineState) (h : Inputs d s) (hLayout : Layout d) :
    ∃ ticks final, ChainExecution prepareSources s ticks final ∧ ticks ≤ 60*d.n*d.n+81 ∧
      Controls (d.n+d.n) d.n 0 d.scratch 0 0 final ∧ Inputs d final ∧
      readMatrix final.memory (slot d.scratch (d.n+d.n) 12) d.n = readMatrix s.memory d.k d.n ∧
      readMatrix final.memory (slot d.scratch (d.n+d.n) 20) d.n = readMatrix s.memory d.childInverse d.n ∧
      readMatrix final.memory (slot d.scratch (d.n+d.n) 22) d.n = readMatrix s.memory d.upper d.n ∧
      readMatrix final.memory (slot d.scratch (d.n+d.n) 24) d.n = readMatrix s.memory d.lower d.n ∧
      readMatrix final.memory (slot d.scratch (d.n+d.n) 26) d.n = readMatrix s.memory d.correction d.n ∧
      (∀ x, x < d.scratch ∨ workspaceEnd d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 4500 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ready,he0,hC0,hI0,hm0,hr0,hi0⟩ := controls_trace d s h
  obtain ⟨t1,s1,he1,ht1,hC1,hK1,hm1,hi1,hr1⟩ := copy_slot_trace d.n d.scratch 4501 d.k 12
    ready hC0 (by decide) hI0.k_eq hLayout.1
  have hI1 := Inputs.transfer d hI0 (by intro i hlo hhi;exact hi1 i hlo)
  obtain ⟨t2,s2,he2,ht2,hC2,hT2,hm2,hi2,hr2⟩ := copy_slot_trace d.n d.scratch 4505 d.childInverse 20
    s1 hC1 (by decide) hI1.childInverse_eq hLayout.2.2.2.2.1
  have hI2 := Inputs.transfer d hI1 (by intro i hlo hhi;exact hi2 i hlo)
  obtain ⟨t3,s3,he3,ht3,hC3,hU3,hm3,hi3,hr3⟩ := copy_slot_trace d.n d.scratch 4503 d.upper 22
    s2 hC2 (by decide) hI2.upper_eq hLayout.2.2.1
  have hI3 := Inputs.transfer d hI2 (by intro i hlo hhi;exact hi3 i hlo)
  obtain ⟨t4,s4,he4,ht4,hC4,hL4,hm4,hi4,hr4⟩ := copy_slot_trace d.n d.scratch 4504 d.lower 24
    s3 hC3 (by decide) hI3.lower_eq hLayout.2.2.2.1
  have hI4 := Inputs.transfer d hI3 (by intro i hlo hhi;exact hi4 i hlo)
  obtain ⟨t5,final,he5,ht5,hC5,hW5,hm5,hi5,hr5⟩ := copy_slot_trace d.n d.scratch 4502 d.correction 26
    s4 hC4 (by decide) hI4.correction_eq hLayout.2.1
  have hI5 := Inputs.transfer d hI4 (by intro i hlo hhi;exact hi5 i hlo)
  have hLow1 := slot_prefix_frame d.scratch d.n 12 ready.memory s1.memory hm1
  have hLow2 := slot_prefix_frame d.scratch d.n 20 s1.memory s2.memory hm2
  have hLow3 := slot_prefix_frame d.scratch d.n 22 s2.memory s3.memory hm3
  have hLow4 := slot_prefix_frame d.scratch d.n 24 s3.memory s4.memory hm4
  have hLow5 := slot_prefix_frame d.scratch d.n 26 s4.memory final.memory hm5
  have low1 (x : ℕ) (hx : x < d.scratch) : s1.memory x = s.memory x :=
    (hLow1 x hx).trans (congrFun hm0 x)
  have low2 (x : ℕ) (hx : x < d.scratch) : s2.memory x = s.memory x :=
    (hLow2 x hx).trans (low1 x hx)
  have low3 (x : ℕ) (hx : x < d.scratch) : s3.memory x = s.memory x :=
    (hLow3 x hx).trans (low2 x hx)
  have low4 (x : ℕ) (hx : x < d.scratch) : s4.memory x = s.memory x :=
    (hLow4 x hx).trans (low3 x hx)
  have hK : readMatrix final.memory (slot d.scratch (d.n+d.n) 12) d.n = readMatrix s.memory d.k d.n := by
    rw [earlier_slot_frame _ _ 12 26 s4.memory final.memory (by decide) hm5,
      earlier_slot_frame _ _ 12 24 s3.memory s4.memory (by decide) hm4,
      earlier_slot_frame _ _ 12 22 s2.memory s3.memory (by decide) hm3,
      earlier_slot_frame _ _ 12 20 s1.memory s2.memory (by decide) hm2,hK1,hm0]
  have hT : readMatrix final.memory (slot d.scratch (d.n+d.n) 20) d.n = readMatrix s.memory d.childInverse d.n := by
    rw [earlier_slot_frame _ _ 20 26 s4.memory final.memory (by decide) hm5,
      earlier_slot_frame _ _ 20 24 s3.memory s4.memory (by decide) hm4,
      earlier_slot_frame _ _ 20 22 s2.memory s3.memory (by decide) hm3,hT2]
    exact NLAMatrixPaddingMemory.readMatrix_low_frame s.memory s1.memory _ _ d.scratch hLayout.2.2.2.2.1 low1
  have hU : readMatrix final.memory (slot d.scratch (d.n+d.n) 22) d.n = readMatrix s.memory d.upper d.n := by
    rw [earlier_slot_frame _ _ 22 26 s4.memory final.memory (by decide) hm5,
      earlier_slot_frame _ _ 22 24 s3.memory s4.memory (by decide) hm4,hU3]
    exact NLAMatrixPaddingMemory.readMatrix_low_frame s.memory s2.memory _ _ d.scratch hLayout.2.2.1 low2
  have hL : readMatrix final.memory (slot d.scratch (d.n+d.n) 24) d.n = readMatrix s.memory d.lower d.n := by
    rw [earlier_slot_frame _ _ 24 26 s4.memory final.memory (by decide) hm5,hL4]
    exact NLAMatrixPaddingMemory.readMatrix_low_frame s.memory s3.memory _ _ d.scratch hLayout.2.2.2.1 low3
  have hW : readMatrix final.memory (slot d.scratch (d.n+d.n) 26) d.n = readMatrix s.memory d.correction d.n := by
    rw [hW5]
    exact NLAMatrixPaddingMemory.readMatrix_low_frame s.memory s4.memory _ _ d.scratch hLayout.2.1 low4
  have hAll := NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append he0 he1) he2) he3) he4) he5
  refine ⟨11+t1+t2+t3+t4+t5,final,?_,by nlinarith only [ht1,ht2,ht3,ht4,ht5],hC5,hI5,hK,hT,hU,hL,hW,?_,?_,?_⟩
  · simpa only [NLAStructuredInverseBlockJoinProgram.prepareSources,List.append_assoc] using hAll
  · intro x hx
    exact (slot_outer_frame d 26 (by decide) s4.memory final.memory hm5 x hx).trans
      ((slot_outer_frame d 24 (by decide) s3.memory s4.memory hm4 x hx).trans
      ((slot_outer_frame d 22 (by decide) s2.memory s3.memory hm3 x hx).trans
      ((slot_outer_frame d 20 (by decide) s1.memory s2.memory hm2 x hx).trans
      ((slot_outer_frame d 12 (by decide) ready.memory s1.memory hm1 x hx).trans (congrFun hm0 x)))))
  · intro i hi
    exact (hi5 i hi).trans ((hi4 i hi).trans ((hi3 i hi).trans ((hi2 i hi).trans ((hi1 i hi).trans (hi0 i hi)))))
  · intro i hi
    exact (hr5 i hi).trans ((hr4 i hi).trans ((hr3 i hi).trans ((hr2 i hi).trans ((hr1 i hi).trans (congrFun hr0 i)))))

end NLAStructuredInverseBlockJoinPrepare
