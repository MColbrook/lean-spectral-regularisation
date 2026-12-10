module

public import SpectralRegularisation.Implementation.RootSeedHessenbergOuterContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

theorem outer_ready_after {n : ℕ} {s u : MachineState} {p q col : Fin n}
    (hr : OuterReady n s) (ha : s.indices 21<n) (ho : StepOutput n s u p q col) :
    let v:=outerControlState {u with pc:=outerAfterBase}
    OuterReady n v ∧ outerRank n (v.indices 19) (v.indices 21)<outerRank n (s.indices 19) (s.indices 21) ∧
      ((v.pc=6 ∧ v.indices 21<n) ∨ (v.pc=outerHaltPc ∧ n ≤ v.indices 19+2)) := by
  let v:=outerControlState {u with pc:=outerAfterBase}
  have hf:=outer_control_frame {u with pc:=outerAfterBase}
  have hv:=outer_control_values {u with pc:=outerAfterBase}
  have h0 : v.indices 0=n := (hf.2.2 0 (by decide) (by decide) (by decide)).trans ho.count
  have h15 : v.indices 15=s.indices 15 := (hf.2.2 15 (by decide) (by decide) (by decide)).trans ho.hbase
  have h16 : v.indices 16=s.indices 16 := (hf.2.2 16 (by decide) (by decide) (by decide)).trans ho.ubase
  have h17 : v.indices 17=s.indices 17 := (hf.2.2 17 (by decide) (by decide) (by decide)).trans ho.vbase
  have h19 : v.indices 19=(if s.indices 21+1<n then s.indices 19 else s.indices 19+1) := by
    simpa only [ho.second,ho.count,ho.column] using hv.1
  have h20 : v.indices 20=(if s.indices 21+1<n then s.indices 20 else s.indices 19+2) := by
    simpa only [ho.second,ho.count,ho.column,ho.first] using hv.2.1
  have h21 : v.indices 21=(if s.indices 21+1<n then s.indices 21+1 else s.indices 19+3) := by
    simpa only [ho.second,ho.count,ho.column] using hv.2.2.1
  have hpc : v.pc=(if s.indices 21+1<n then 6 else if s.indices 19+3<n then 6 else outerHaltPc) := by
    simpa only [ho.second,ho.count,ho.column] using hv.2.2.2
  have had:=outer_rank_advance hr.target_lower ha
  have hReady : OuterReady n v := by
    constructor
    · exact h0
    · rw [h19,h20,hr.first]
      split <;> omega
    · rw [h19,h21]
      exact had.1
    · rw [h21]
      exact had.2.1
    · exact (hf.2.2 48600 (by decide) (by decide) (by decide)).trans
        ((ho.indices 48600 (by omega)).trans hr.one)
    · exact (hf.2.2 48601 (by decide) (by decide) (by decide)).trans
        ((ho.indices 48601 (by omega)).trans hr.two)
    · simpa only [h15,h16] using hr.hu
    · simpa only [h15,h17] using hr.hv
    · simpa only [h16,h17] using hr.uv
  refine ⟨hReady,?_,?_⟩
  · exact lt_of_eq_of_lt (congrArg₂ (fun j q => outerRank n j q) h19 h21) had.2.2
  · by_cases hq : s.indices 21+1<n
    · left
      exact ⟨by rw [hpc,if_pos hq],lt_of_eq_of_lt h21 (by simpa only [if_pos hq] using hq)⟩
    · by_cases hj : s.indices 19+3<n
      · left
        exact ⟨by rw [hpc,if_neg hq,if_pos hj],lt_of_eq_of_lt h21 (by simpa only [if_neg hq] using hj)⟩
      · right
        refine ⟨by rw [hpc,if_neg hq,if_neg hj],?_⟩
        rw [h19,if_neg hq]
        omega

theorem outer_ready_initial (s : MachineState) (hn : 2 ≤ s.indices 0)
    (hHU : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 15 ∨
      s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 16)
    (hHV : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 15 ∨
      s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 17)
    (hUV : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 16 ∨
      s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 17) :
    OuterReady (s.indices 0) (outerInitialState s) := by
  obtain ⟨h0,h15,h16,h17,h18,h19,h20,h21,hOne,hTwo⟩:=outer_initial_values s
  constructor
  · exact h0
  · rw [h19,h20]
  · rw [h19,h21]
  · simpa only [h21] using hn
  · exact hOne
  · exact hTwo
  · simpa only [h15,h16] using hHU
  · simpa only [h15,h17] using hHV
  · simpa only [h16,h17] using hUV

end NLARootSeedHessenbergPair
end
