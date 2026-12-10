module

/- Attributed source port of PolynomialInterpolationLevelCallsWork; original pinned source SHA256 73532e1259c799b6ed645266f06f9bb0c00645ecc63507d0b271dd7e810f299f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationLevelProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialInterpolationLevelCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAFFTClientPolynomialInterpolationLevelProgram

theorem row_execute (k P a b f g output : ℕ) (hk : 32 ≤ k) (hP : 0 < P)
    (hA : a+2*P ≤ output) (hB : b+2*P ≤ output)
    (hF : f+2*P ≤ output) (hG : g+2*P ≤ output)
    (A B F G : Polynomial ℂ)
    (hDegreeA : A.degree < (P : WithBot ℕ)) (hDegreeB : B.degree < (P : WithBot ℕ))
    (hDegreeF : F.degree < (P : WithBot ℕ)) (hDegreeG : G.degree < (P : WithBot ℕ))
    (s : MachineState) (hpc : s.pc = 18)
    (hCount : s.indices 1100 = P) (hASrc : s.indices 1101 = a) (hBSrc : s.indices 1102 = b)
    (hFSrc : s.indices 1103 = f) (hGSrc : s.indices 1104 = g) (hOutput : s.indices 1105 = output)
    (hAWords : ∀ i < P, readComplex s.memory a i = A.coeff i)
    (hBWords : ∀ i < P, readComplex s.memory b i = B.coeff i)
    (hFWords : ∀ i < P, readComplex s.memory f i = F.coeff i)
    (hGWords : ∀ i < P, readComplex s.memory g i = G.coeff i) :
    ∃ ticks final, execute (levelProgram k) ticks s = some final ∧
      final.pc = (rowCode k).length+18 ∧ ticks ≤ rowClock k P+1 ∧
      (∀ i < 2*P-1, readComplex final.memory output i = (A*F+B*G).coeff i) ∧
      (∀ z, z < output ∨ output+rowExtent k P ≤ z → final.memory z = s.memory z) ∧
      (∀ r, 1120 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨ticks,result,he,hStop,hp,hStride,hw,hm,hi,hr,ht⟩ :=
    NLAFFTClientPolynomialRowMachine.concreteRowProgram_in_caller (beforeRow k) (tail k)
      (.copy 0 0 ((rowCode k).length+18)) k hk P a b f g output hP hA hB hF hG
      A B F G hDegreeA hDegreeB hDegreeF hDegreeG s
      (hpc.trans (beforeRow_length k).symm) hCount hASrc hBSrc hFSrc hGSrc hOutput
      hAWords hBWords hFWords hGWords
  let final : MachineState := {result with pc := (rowCode k).length+18}
  change (levelProgram k)[result.pc]? = some (.copy 0 0 ((rowCode k).length+18)) at hStop
  have hReturn : execute (levelProgram k) 1 result = some final := by
    simp [execute,step,hStop,final]
  have hTrace : execute (levelProgram k) (ticks+1) s = some final := by
    rw [execute_add]
    change Option.bind (execute (embedProgram (beforeRow k)
      (NLAFFTClientPolynomialRowMachine.concreteRowProgram k) (tail k)
      (.copy 0 0 ((rowCode k).length+18))) ticks s) _ = _
    rw [he,Option.bind_some]
    exact hReturn
  refine ⟨ticks+1,final,hTrace,rfl,by exact Nat.add_le_add_right ht 1,hw,hm,?_,hr⟩
  intro r hr'
  exact hi r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end NLAFFTClientPolynomialInterpolationLevelCalls
