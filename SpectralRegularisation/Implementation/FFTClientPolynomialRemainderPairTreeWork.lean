module

/- Attributed source port of PolynomialRemainderPairTreeWork; original pinned source SHA256 66e9f21147ada9959c86b4305fc2d3138bd7514ed57f3c652ed18169eac2717a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderPairWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderUniformClockWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderPairTree
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialRemainderPairProgram
  NLAFFTClientPolynomialRemainderPairCalls NLAFFTClientPolynomialRemainderPair NLAFFTClientPolynomialRemainderUniformClock
  NLAPolynomialProductTreeAlgebra NLAPolynomialRemainderTreeAlgebra

def pairClock (k R : ℕ) : ℕ := 2*uniformDivisionClock k (2*R+1)+38*R+121

theorem pairProgram_uniform (k R psrc qsrc stride output W : ℕ) (hk : 32 ≤ k)
    (hPBefore : psrc+4*R ≤ output) (hQBefore : qsrc+stride+2*(R+1) ≤ output) (hOutputBefore : output+4*R ≤ W)
    (p left right : Polynomial ℂ) (hLeft : left.Monic) (hRight : right.Monic)
    (hp : p.degree < ((2*R : ℕ) : WithBot ℕ)) (hLeftDegree : left.degree ≤ (R : WithBot ℕ))
    (hRightDegree : right.degree ≤ (R : WithBot ℕ)) (s : MachineState) (hpc : s.pc = 0)
    (hR : s.indices 2400 = R) (hPBase : s.indices 2401 = psrc) (hQBase : s.indices 2402 = qsrc)
    (hOutput : s.indices 2403 = output) (hW : s.indices 2404 = W) (hStride : s.indices 2405 = stride)
    (hPWords : ∀ i < 2*R, readComplex s.memory psrc i = p.coeff i)
    (hLeftWords : ∀ i < R+1, readComplex s.memory qsrc i = left.coeff i)
    (hRightWords : ∀ i < R+1, readComplex s.memory (qsrc+stride) i = right.coeff i) :
    ∃ steps final, execute (pairProgram k) steps s = some final ∧ Halted (pairProgram k) final ∧
      final.pc = address k 4 ∧ steps ≤ pairClock k R ∧
      (∀ i < R, readComplex final.memory output i = (p %ₘ left).coeff i) ∧
      (∀ i < R, readComplex final.memory (output+2*R) i = (p %ₘ right).coeff i) ∧
      (∀ x, (x < output ∨ output+4*R ≤ x) → (x < W ∨ workspaceEnd k R W ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 2420 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,he,hh,hpFinal,ht,hl,hr,hm,hi,hreg⟩ := pairProgram_correct k R psrc qsrc stride output W hk
    hPBefore hQBefore hOutputBefore p left right hLeft hRight hp hLeftDegree hRightDegree
    s hpc hR hPBase hQBase hOutput hW hStride hPWords hLeftWords hRightWords
  have hClockLeft := divisionClock_le_uniform k (2*R) (R+1) left.natDegree (2*R+1) hk (by omega) (by omega)
    (by have hd := Polynomial.natDegree_le_of_degree_le hLeftDegree;omega)
  have hClockRight := divisionClock_le_uniform k (2*R) (R+1) right.natDegree (2*R+1) hk (by omega) (by omega)
    (by have hd := Polynomial.natDegree_le_of_degree_le hRightDegree;omega)
  exact ⟨t,final,he,hh,hpFinal,by unfold pairClock;omega,hl,hr,hm,hi,hreg⟩

theorem tree_pair_correct (k m h j psrc qsrc stride output W : ℕ) (hk : 32 ≤ k)
    (hPBefore : psrc+4*(2^h) ≤ output) (hQBefore : qsrc+stride+2*(2^h+1) ≤ output)
    (hOutputBefore : output+4*(2^h) ≤ W) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (s : MachineState) (hpc : s.pc = 0)
    (hR : s.indices 2400 = 2^h) (hPBase : s.indices 2401 = psrc) (hQBase : s.indices 2402 = qsrc)
    (hOutput : s.indices 2403 = output) (hW : s.indices 2404 = W) (hStride : s.indices 2405 = stride)
    (hPWords : ∀ c < 2*(2^h), readComplex s.memory psrc c = (nodeRemainder p m points (h+1) j).coeff c)
    (hLeftWords : ∀ c < 2^h+1, readComplex s.memory qsrc c = (nodePolynomial m points h (2*j)).coeff c)
    (hRightWords : ∀ c < 2^h+1, readComplex s.memory (qsrc+stride) c = (nodePolynomial m points h (2*j+1)).coeff c) :
    ∃ steps final, execute (pairProgram k) steps s = some final ∧ Halted (pairProgram k) final ∧
      final.pc = address k 4 ∧ steps ≤ pairClock k (2^h) ∧
      (∀ c < 2^h, readComplex final.memory output c = (nodeRemainder p m points h (2*j)).coeff c) ∧
      (∀ c < 2^h, readComplex final.memory (output+2*(2^h)) c = (nodeRemainder p m points h (2*j+1)).coeff c) ∧
      (∀ x, (x < output ∨ output+4*(2^h) ≤ x) → (x < W ∨ workspaceEnd k (2^h) W ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 2420 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  have hp : (nodeRemainder p m points (h+1) j).degree < ((2*(2^h) : ℕ) : WithBot ℕ) := by
    simpa only [pow_succ,Nat.mul_comm] using nodeRemainder_degree p m points (h+1) j
  have hLeftDegree : (nodePolynomial m points h (2*j)).degree ≤ ((2^h : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans (by exact_mod_cast nodePolynomial_natDegree m points h (2*j))
  have hRightDegree : (nodePolynomial m points h (2*j+1)).degree ≤ ((2^h : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans (by exact_mod_cast nodePolynomial_natDegree m points h (2*j+1))
  obtain ⟨t,final,he,hh,hpFinal,ht,hl,hr,hm,hi,hreg⟩ := pairProgram_uniform k (2^h) psrc qsrc stride output W hk
    hPBefore hQBefore hOutputBefore (nodeRemainder p m points (h+1) j)
    (nodePolynomial m points h (2*j)) (nodePolynomial m points h (2*j+1))
    (nodePolynomial_monic m points h (2*j)) (nodePolynomial_monic m points h (2*j+1))
    hp hLeftDegree hRightDegree s hpc hR hPBase hQBase hOutput hW hStride hPWords hLeftWords hRightWords
  exact ⟨t,final,he,hh,hpFinal,ht,by simpa only [nodeRemainder_left] using hl,
    by simpa only [nodeRemainder_right] using hr,hm,hi,hreg⟩

end NLAFFTClientPolynomialRemainderPairTree
