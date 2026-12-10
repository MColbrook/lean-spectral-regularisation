module

/- Attributed source port of PolynomialProductTreeLevelCallsWork; original pinned source SHA256 d1e5980cdea9a1642d4f602865f06dbb514d6d1ac06c4fb98b366935cb4f20ec. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeLevelWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeLevelCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialProductTreeLevel

theorem product_execute (k P a b out : ℕ) (hk : 32 ≤ k) (hP : 0 < P)
    (p q : Polynomial ℂ) (hp : p.degree < (P : WithBot ℕ)) (hq : q.degree < (P : WithBot ℕ))
    (ha : a+2*P ≤ out ∨ out+4*P+NLAQuotientProductClientBackend.scratchWords k P ≤ a)
    (hb : b+2*P ≤ out ∨ out+4*P+NLAQuotientProductClientBackend.scratchWords k P ≤ b)
    (s : MachineState) (hpc : s.pc = 18) (h0 : s.indices 0 = P) (h1 : s.indices 1 = P)
    (h15 : s.indices 15 = a) (h16 : s.indices 16 = b) (h17 : s.indices 17 = out)
    (h18 : s.indices 18 = out+4*P)
    (hLeft : ∀ i < P, readComplex s.memory a i = p.coeff i)
    (hRight : ∀ i < P, readComplex s.memory b i = q.coeff i) :
    ∃ steps final, execute (levelProgram k) steps s = some final ∧
      final.pc = (NLAQuotientProductClientBackend.rootProgram k).length+18 ∧
      steps ≤ NLAQuotientProductClientBackend.rootClock k P+1 ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (p*q).coeff i) ∧
      (∀ x, x < out ∨ out+4*P+NLAQuotientProductClientBackend.scratchWords k P ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,result,he,hStop,hStopPC,hw,hm,hi,hr,ht⟩ :=
    (NLAQuotientProductClientBackend.productBackend k hk).run (beforeProduct k) (tail k)
      (.copy 0 0 ((NLAQuotientProductClientBackend.rootProgram k).length+18)) P a b out p q s hP hp hq ha hb
      (hpc.trans (beforeProduct_length k).symm) h0 h1 h15 h16 h17 h18 hLeft hRight
  let final := NLAToomDFSController.jumpState result ((NLAQuotientProductClientBackend.rootProgram k).length+18)
  have hReturn := NLAToomDFSController.copy_self_execute (levelProgram k) result
    ((NLAQuotientProductClientBackend.rootProgram k).length+18) hStop
  have hTrace : execute (levelProgram k) (t+1) s = some final := by
    rw [execute_add]
    change Option.bind (execute (embedProgram (beforeProduct k) (NLAQuotientProductClientBackend.rootProgram k)
      (tail k) (.copy 0 0 ((NLAQuotientProductClientBackend.rootProgram k).length+18))) t s) _ = _
    rw [he,Option.bind_some]
    exact hReturn
  exact ⟨t+1,final,hTrace,rfl,by omega,hw,hm,hi,hr⟩

theorem scratch_extent (k P : ℕ) :
    4*P+NLAQuotientProductClientBackend.scratchWords k P = (67*k+4)*P := by
  unfold NLAQuotientProductClientBackend.scratchWords
  ring

end NLAFFTClientPolynomialProductTreeLevelCalls
