module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilStateWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilSaveWork

@[expose] public section

/-! Actual three-stage prefix: charged SSA, two scalar saves and the
existing fixed ordinary-word conjugation loop. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

structure Conjugated (n : ℕ) (initial final : MachineState) : Prop where
  words : ∀ k : ℕ,k < n →
    NLAPolynomialDegree.readComplex final.memory (initial.indices 31) k=
      star (NLAPolynomialDegree.readComplex initial.memory (initial.indices 110013) k)
  cache : ∀ i : ℕ,126000 ≤ i → i < 126200 →
    final.indices i=(prepared initial).indices i
  scalar_real : final.registers 126020=initial.registers 20
  scalar_imag : final.registers 126021=initial.registers 21
  indices : ∀ i : ℕ,90000 ≤ i → (i < 116060 ∨ 116093 ≤ i) →
    (i < 126000 ∨ 126200 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i : ℕ,83 ≤ i → (i < 126000 ∨ 126200 ≤ i) →
    final.registers i=initial.registers i
  memory : ∀ a : ℕ,a < initial.indices 31 ∨ arena n (initial.indices 31) ≤ a →
    final.memory a=initial.memory a

theorem conjugate_prefix (n : ℕ) (initial : MachineState) (hn : initial.indices 0=n)
    (hs : initial.indices 110013+2*n ≤ initial.indices 31) :
    ∃ ticks final,ChainExecution (sources.take 3) initial ticks final ∧
      ticks ≤ 37*n+44 ∧ Conjugated n initial final := by
  let ready:=prepared initial
  let start:=saved {ready with pc:=0}
  have hv:=prepared_values initial
  have hCache : NLALocalIterationMixedMomentConjugateData.Cache n
      (initial.indices 110013) (initial.indices 31) {start with pc:=0} := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact hv.2.2.2.2.2.2.2.2.2.1.trans hn
    · exact hv.2.2.2.2.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCounter : start.indices 116070=0:=hv.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨tc,done,he,hh,ht,hc⟩:=
    NLALocalIterationMixedMomentConjugateLoop.conjugateProgram_correct n
      (initial.indices 110013) (initial.indices 31) {start with pc:=0} rfl hCache hCounter hs
  have hSetup:=NLANaturalIndexCode.program_correct initialAssignments {initial with pc:=0} rfl
  have hSave:=save_correct {ready with pc:=0} rfl
  refine ⟨38+1+(2+1+(tc+1+0)),done,?_,by omega,?_⟩
  · have h : ChainExecution [NLANaturalIndexCode.program initialAssignments,saveProgram,
        NLALocalIterationMixedMomentConjugateData.conjugateProgram] initial
        (38+1+(2+1+(tc+1+0))) done :=
      .cons _ _ initial ready done 38 _ hSetup.1 hSetup.2.1
        (.cons _ _ ready start done 2 _ hSave.1 hSave.2
          (.cons _ _ start done done tc 0 he hh (.nil done)))
    simpa only [sources,List.take] using h
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro k hk
      exact (hc.words k hk).trans (congrArg star (congrArg
        (fun m=>NLAPolynomialDegree.readComplex m (initial.indices 110013) k)
        (prepared_memory initial)))
    · intro i hi hj
      exact hc.indices i (by omega) (Or.inr (by omega))
    · exact (hc.registers 126020 (by decide)).trans
        ((saved_values {ready with pc:=0}).1.trans
          (congrFun (prepared_reals initial) 20))
    · exact (hc.registers 126021 (by decide)).trans
        ((saved_values {ready with pc:=0}).2.trans
          (congrFun (prepared_reals initial) 21))
    · intro i hi h1 h2
      exact (hc.indices i (by omega) (by omega)).trans (prepared_frame initial i h1 h2)
    · intro i hi hout
      exact (hc.registers i hi).trans
        ((saved_frame {ready with pc:=0} i (by omega) (by omega)).trans
          (congrFun (prepared_reals initial) i))
    · intro a ha
      exact (hc.memory a (by simpa only [arena] using ha)).trans
        (congrFun (prepared_memory initial) a)

end NLARootFirstIndividualPencil
end
