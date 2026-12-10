module

/- Actual finite fixed-radix interpolation calls with derived ordinary-array
polynomial refinement and protected point-product inputs. -/
public import SpectralRegularisation.Implementation.ToomInterpolationCallWork

@[expose] public section

noncomputable section

namespace NLAToomInterpolationStage

open DeterministicSpectralRegularisation NLAToomWeightedAccumulate
open NLAToomInterpolationCall NLAFixedArityToom NLAToomCoefficientSemantics Polynomial
open scoped BigOperators

def addTerms {N : ℕ} (d : ℕ) (q : Fin N → Polynomial ℂ) :
    List (Fin N × Fin N) → Polynomial ℂ → Polynomial ℂ
  | [], p => p
  | (i, j) :: rest, p => addTerms d q rest
      (p + interpolationWeight integerNode i j • (X ^ (d * i.val) * q j))

def interpolationCode {N : ℕ} : List (Fin N × Fin N) → ℕ → Program
  | [], _ => []
  | (i, j) :: rest, start => interpolationCallCode i j start ++ interpolationCode rest (start + 37)

theorem interpolationCode_length {N : ℕ} (pairs : List (Fin N × Fin N)) (start : ℕ) :
    (interpolationCode pairs start).length = 37 * pairs.length := by
  induction pairs generalizing start with
  | nil => simp [interpolationCode]
  | cons pair rest ih => cases pair; simp [interpolationCode, interpolationCallCode_length, ih]; omega

theorem interpolationCode_correct {N : ℕ} (pairs : List (Fin N × Fin N))
    (before after : Program) (p : Polynomial ℂ) (q : Fin N → Polynomial ℂ)
    (M C d products output : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hProductStride : s.indices 33 = 2 * C) (hProducts : s.indices 34 = products)
    (hShiftStride : s.indices 35 = 2 * d) (hOutput : s.indices 36 = output)
    (hCount : s.indices 37 = C)
    (hFits : ∀ i : Fin N, d * i.val + C ≤ M) (hDegree : ∀ j, (q j).degree < C)
    (hInputWords : ∀ j : Fin N, ∀ t < C, complexWord s.memory (products + 2 * C * j.val) t = (q j).coeff t)
    (hOutputWords : ∀ t < M, complexWord s.memory output t = p.coeff t)
    (hSeparate : output + 2 * M ≤ products ∨ products + 2 * C * N ≤ output) :
    ∃ steps final, execute (before ++ interpolationCode pairs before.length ++ after) steps s = some final ∧
      final.pc = before.length + 37 * pairs.length ∧
      (∀ t < M, complexWord final.memory output t = (addTerms d q pairs p).coeff t) ∧
      (∀ j : Fin N, ∀ t < C, complexWord final.memory (products + 2 * C * j.val) t = (q j).coeff t) ∧
      (∀ address, address < output ∨ output + 2 * M ≤ address → final.memory address = s.memory address) ∧
      (∀ r, 29 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ pairs.length * (22 * C + 16) := by
  induction pairs generalizing before p s with
  | nil =>
    refine ⟨0, s, rfl, by simpa using hpc, hOutputWords, hInputWords, ?_, ?_, ?_, by simp⟩
    · intro address hA; rfl
    · intro r hR; rfl
    · intro r hR; rfl
  | cons pair rest ih =>
    rcases pair with ⟨i, j⟩
    let tail := interpolationCode rest (before.length + 37) ++ after
    obtain ⟨t, middle, he, hp, hw, hf, hi, hr, ht⟩ :=
      interpolationCall_correct i j before tail p (q j) M C d products output s hpc
        hProductStride hProducts hShiftStride hOutput hCount (hFits i) (hDegree j)
        (hInputWords j) hOutputWords hSeparate
    have hWhole : ∀ address, address < output ∨ output + 2 * M ≤ address →
        middle.memory address = s.memory address := by
      intro address hA
      exact hf address (by have hFit := hFits i; omega)
    have hInputs : ∀ a : Fin N, ∀ t < C,
        complexWord middle.memory (products + 2 * C * a.val) t = (q a).coeff t := by
      intro a t hT
      have hRow : 2 * C * a.val + 2 * C ≤ 2 * C * N := by
        simpa [Nat.mul_succ] using Nat.mul_le_mul_left (2 * C) (Nat.succ_le_of_lt a.isLt)
      have hRe := hWhole (products + 2 * C * a.val + 2 * t)
        (by rcases hSeparate with h | h <;> omega)
      have hIm := hWhole (products + 2 * C * a.val + 2 * t + 1)
        (by rcases hSeparate with h | h <;> omega)
      have hWord : complexWord middle.memory (products + 2 * C * a.val) t =
          complexWord s.memory (products + 2 * C * a.val) t := by
        apply Complex.ext <;> dsimp [complexWord] <;> assumption
      exact hWord.trans (hInputWords a t hT)
    let nextBefore := before ++ interpolationCallCode i j before.length
    have hBefore : nextBefore.length = before.length + 37 := by
      simp [nextBefore, interpolationCallCode_length]
    obtain ⟨tt, final, heTail, hpTail, hwTail, hInputFinal, hfTail, hiTail, hrTail, htTail⟩ :=
      ih nextBefore (p + interpolationWeight integerNode i j • (X ^ (d * i.val) * q j)) middle
        (by simpa [hBefore] using hp)
        ((hi 33 (by omega)).trans hProductStride) ((hi 34 (by omega)).trans hProducts)
        ((hi 35 (by omega)).trans hShiftStride) ((hi 36 (by omega)).trans hOutput)
        ((hi 37 (by omega)).trans hCount) hInputs hw
    have hProgram : before ++ interpolationCode ((i, j) :: rest) before.length ++ after =
        before ++ interpolationCallCode i j before.length ++ tail := by
      simp [interpolationCode, tail, List.append_assoc]
    have hTailProgram : before ++ interpolationCallCode i j before.length ++ tail =
        nextBefore ++ interpolationCode rest nextBefore.length ++ after := by
      simp [tail, nextBefore, interpolationCallCode_length, List.append_assoc]
    refine ⟨t + tt, final, ?_, ?_, hwTail, hInputFinal, ?_, ?_, ?_, ?_⟩
    · rw [hProgram, execute_add, he, Option.bind_some, hTailProgram]
      exact heTail
    · rw [hpTail, hBefore]
      simp only [List.length_cons]
      omega
    · intro address hA
      exact (hfTail address hA).trans (hWhole address hA)
    · intro r hR
      exact (hiTail r hR).trans (hi r hR)
    · intro r hR
      exact (hrTail r hR).trans (hr r hR)
    · calc
        t + tt ≤ (22 * C + 16) + rest.length * (22 * C + 16) := by omega
        _ = ((i, j) :: rest).length * (22 * C + 16) := by simp; ring

theorem addTerms_eq_sum {N : ℕ} (d : ℕ) (q : Fin N → Polynomial ℂ)
    (pairs : List (Fin N × Fin N)) (p : Polynomial ℂ) :
    addTerms d q pairs p = p + (pairs.map (fun pair =>
      interpolationWeight integerNode pair.1 pair.2 • (X ^ (d * pair.1.val) * q pair.2))).sum := by
  induction pairs generalizing p with
  | nil => simp [addTerms]
  | cons pair rest ih =>
    cases pair
    simp [addTerms, ih, add_assoc]

def allPairs (N : ℕ) : List (Fin N × Fin N) :=
  List.ofFn (fun t : Fin (N * N) => finProdFinEquiv.symm t)

theorem allPairs_length (N : ℕ) : (allPairs N).length = N * N := by simp [allPairs]

theorem allPairs_sum {N : ℕ} (f : Fin N × Fin N → Polynomial ℂ) :
    ((allPairs N).map f).sum = ∑ i, ∑ j, f (i, j) := by
  have h := Equiv.sum_comp (finProdFinEquiv.symm : Fin (N * N) ≃ Fin N × Fin N) f
  simpa [allPairs, List.map_ofFn, List.sum_ofFn, Fintype.sum_prod_type] using h

theorem addTerms_allPairs (k d : ℕ) (q : Fin (2 * k - 1) → Polynomial ℂ) :
    addTerms d q (allPairs (2 * k - 1)) 0 = combineProducts k d q := by
  rw [addTerms_eq_sum, zero_add, allPairs_sum, combineProducts_eq_weighted_shifts]

end NLAToomInterpolationStage
