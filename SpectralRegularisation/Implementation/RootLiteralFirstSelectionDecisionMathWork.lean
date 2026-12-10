module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork

@[expose] public section

/-! Exact return semantics of the original first selection. Empty strict
violation count means every index meets the threshold, including equality.
The terminal m=1 helper is never used to permit a terminal violation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector

theorem decision_halted_pc (s : MachineState) (hh : Halted decisionProgram s) : s.pc=5 := by
  have hBound : s.pc<6 := by
    simpa only [decisionProgram,List.length_cons,List.length_nil] using
      (List.getElem?_eq_some_iff.mp hh).1
  have hFinite : ∀ i : Fin 6,decisionProgram[i.val]?=some .halt → i.val=5 := by decide
  exact hFinite ⟨s.pc,hBound⟩ hh

theorem bad_zero_all (s : MachineState) (h : badCount s=0) :
    ∀ i : ℕ,i<s.indices 0 → score s i ≤ (s.registers 114001)^2 := by
  have hf : ((List.range (s.indices 0)).filter
      (fun i=>decide ((s.registers 114001)^2<score s i)))=[] := List.length_eq_zero_iff.mp h
  intro i hi
  by_contra hbad
  have hm : i∈(List.range (s.indices 0)).filter
      (fun i=>decide ((s.registers 114001)^2<score s i)) := by
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨hi,lt_of_not_ge hbad⟩
  rw [hf] at hm
  exact List.not_mem_nil hm

theorem initial_dispatch_value (n : ℕ) (helper bad m W raw : ℕ)
    (hh : helper=NLARootInitialPhasePolicy.initialDepth n)
    (hr : raw=if bad ≤ (if n<1048576 then 0 else m) then 0 else if n ≤ W then 1 else 2) :
    (if helper<2 then raw else if bad=0 then 0 else 3)=
      if n<1048576 then (if bad=0 then 0 else 3)
      else if bad≤m then 0 else if n≤W then 1 else 2 := by
  by_cases h : n<1048576
  · simp only [hh,NLARootInitialPhasePolicy.initialDepth,if_pos h]
    norm_num
  · simpa only [hh,NLARootInitialPhasePolicy.initialDepth,if_neg h,show (0:ℕ)<2 by decide,
      if_pos] using hr

theorem accelerated_return_count (n bad m W flag : ℕ) (hn : 1048576 ≤ n)
    (hf : flag=if n<1048576 then (if bad=0 then 0 else 3)
      else if bad≤m then 0 else if n≤W then 1 else 2) (h0 : flag=0) : bad≤m := by
  rw [if_neg (by omega)] at hf
  by_contra h
  rw [if_neg h] at hf
  split_ifs at hf <;> omega

end NLARootLiteralFirstSelection
end
