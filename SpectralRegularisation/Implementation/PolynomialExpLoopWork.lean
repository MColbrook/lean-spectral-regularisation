module

public import SpectralRegularisation.Implementation.PolynomialExpRoundWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialExpProgram NLAPolynomialExpLayout NLAPolynomialExpState NLAPolynomialExpRound
open NLAFixedCapacityNewtonExp

theorem loop_from_stage (k d B remaining j : ℕ) (hk : 2≤k) (hTotal : j+remaining=d)
    (g : Polynomial ℂ) (hg : g.degree<((2^d:ℕ):WithBot ℕ)) (hg0 : g.coeff 0=0)
    (s : MachineState) (hpc : s.pc=address k 9) (hData : RoundData k d B s)
    (hB : s.indices 5004=B) (hCounter : s.indices 5019=j)
    (hG : ∀ i<2^d, readComplex s.memory B i=g.coeff i)
    (hF : ∀ i<2^d, readComplex s.memory (currentBase (2^d) B) i=(fixedApprox g d j).coeff i) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 24 ∧
      ticks≤remaining*roundClock k d+1 ∧ final.indices 5019=d ∧
      (∀ i<2^d, readComplex final.memory (currentBase (2^d) B) i=(fixedApprox g d d).coeff i) ∧
      (∀ z, z<currentBase (2^d) B ∨ workspaceEnd k (2^d) B≤z → final.memory z=s.memory z) ∧
      (∀ r, 5000≤r → r≤5020 → r≠5019 → final.indices r=s.indices r) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j=d := by omega
    let final : MachineState := {s with pc := address k 24}
    have he : execute (rootProgram k) 1 s=some final := by
      simpa only [hCounter,hData.depth,hj,lt_self_iff_false,ite_false,final] using guard_execution k s hpc
    exact ⟨1,final,he,rfl,by simp,by simpa only [final,hj] using hCounter,
      by simpa only [final,hj] using hF,by intro z hz;rfl,
      by intro r hLo hHi hNe;rfl,by intro r hr;rfl,by intro r hr;rfl⟩
  | succ remaining ih =>
    have hj : j<d := by omega
    obtain ⟨tr,advanced,heRound,hpcAdvanced,htRound,hCounterAdvanced,hwAdvanced,hmAdvanced,hiAdvanced,hiHighAdvanced,hrAdvanced⟩ :=
      round_execution k d B j hk hj g (fixedApprox g d j) hg (fixedApprox_degree g d j)
        (fixedApprox_constant g hg0 d j) s hpc hData hB hCounter hG hF
    have hDataAdvanced : RoundData k d B advanced := RoundData.transfer k d B s advanced hData
      (by intro r hLo hHi hNe;exact hiAdvanced r (by omega) hHi hNe)
    have hGAdvanced : ∀ i<2^d, readComplex advanced.memory B i=g.coeff i := by
      intro i hi
      exact (words_before_frame B (2^d) (currentBase (2^d) B) s advanced (le_refl _)
        (fun z hz => hmAdvanced z (Or.inl hz)) i hi).trans (hG i hi)
    have hFAdvanced : ∀ i<2^d, readComplex advanced.memory (currentBase (2^d) B) i=(fixedApprox g d (j+1)).coeff i := hwAdvanced
    obtain ⟨tt,final,heTail,hpcFinal,htTail,hCounterFinal,hwFinal,hmFinal,hiFinal,hiHighFinal,hrFinal⟩ :=
      ih (j+1) (by omega) advanced hpcAdvanced hDataAdvanced
        ((hiAdvanced 5004 (by decide) (by decide) (by decide)).trans hB)
        hCounterAdvanced hGAdvanced hFAdvanced
    refine ⟨tr+tt,final,?_,hpcFinal,?_,hCounterFinal,hwFinal,?_,?_,?_,?_⟩
    · rw [execute_add,heRound,Option.bind_some,heTail]
    · rw [Nat.succ_mul]
      omega
    · intro z hz;exact (hmFinal z hz).trans (hmAdvanced z hz)
    · intro r hLo hHi hNe;exact (hiFinal r hLo hHi hNe).trans (hiAdvanced r hLo hHi hNe)
    · intro r hr;exact (hiHighFinal r hr).trans (hiHighAdvanced r hr)
    · intro r hr;exact (hrFinal r hr).trans (hrAdvanced r hr)

end NLAPolynomialExpLoop
