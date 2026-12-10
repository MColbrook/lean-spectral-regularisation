module

public import SpectralRegularisation.Implementation.NodewiseCompleteExecutionWork

@[expose] public section

noncomputable section
namespace NLANodewiseCompleteValues
open DeterministicSpectralRegularisation NLANodewiseQuotient
  NLANodewiseCompleteProgram NLANodewiseCompleteGeometry NLANodewiseCompleteExecution

def readOutput (s : MachineState) (i j : ℕ) : ℂ :=
  complexWord s.memory (s.indices 23+2*(i*s.indices 0+j))

def targetValue (s : MachineState) (i j : ℕ) : ℂ :=
  if complexWord s.memory (s.indices 21+2*i) = complexWord s.memory (s.indices 22+2*j)
  then complexWord s.memory (s.indices 24+2*i)
  else complexWord s.memory (s.indices 20+2*(i*s.indices 0+j)) /
    (complexWord s.memory (s.indices 21+2*i)-complexWord s.memory (s.indices 22+2*j))

theorem targetValue_transfer (s t : MachineState) (h : fixedIndices s t)
    (hm : ∀ a, inputWord s a → t.memory a = s.memory a)
    (i j : ℕ) (hi : i < s.indices 0) (hj : j < s.indices 0) :
    targetValue t i j = targetValue s i j := by
  rcases h with ⟨h0,h20,h21,h22,h23,h24⟩
  have hc := NLANodewiseMaterializeGeometry.cell_lt (s.indices 0) i j hi hj
  have hn0 := hm (s.indices 20+2*(i*s.indices 0+j)) (Or.inl ⟨by omega,by omega⟩)
  have hn1 := hm (s.indices 20+2*(i*s.indices 0+j)+1) (Or.inl ⟨by omega,by omega⟩)
  have ha0 := hm (s.indices 21+2*i) (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have ha1 := hm (s.indices 21+2*i+1) (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have hb0 := hm (s.indices 22+2*j) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
  have hb1 := hm (s.indices 22+2*j+1) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
  have hd0 := hm (s.indices 24+2*i) (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
  have hd1 := hm (s.indices 24+2*i+1) (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
  simp only [targetValue,complexWord,h0,h20,h21,h22,h24,hn0,hn1,ha0,ha1,hb0,hb1,hd0,hd1]
  rfl

theorem rowMajor_injective (n i j r c : ℕ) (hi : i < n) (hj : j < n)
    (hr : r < n) (hc : c < n) (he : i*n+j = r*n+c) : i = r ∧ j = c := by
  have hIR : i = r := by
    rcases lt_trichotomy i r with hlt | heq | hgt
    · have hm := Nat.mul_le_mul_right n (show i+1 ≤ r by omega)
      nlinarith
    · exact heq
    · have hm := Nat.mul_le_mul_right n (show r+1 ≤ i by omega)
      nlinarith
  refine ⟨hIR,?_⟩
  rw [hIR] at he
  omega

theorem body_readOutput_current (s : MachineState) (hTwo : s.indices 7 = 2) :
    readOutput (bodyResult s) (s.indices 4) (s.indices 5) =
      targetValue s (s.indices 4) (s.indices 5) := by
  unfold readOutput
  rw [(body_fixed s).1,(body_fixed s).2.2.2.2.1]
  rw [body_memory s hTwo]
  apply Complex.ext <;> simp [complexWord,targetValue]

theorem body_readOutput_other (s : MachineState) (hTwo : s.indices 7 = 2)
    (i j : ℕ) (hDifferent : i*s.indices 0+j ≠ s.indices 4*s.indices 0+s.indices 5) :
    readOutput (bodyResult s) i j = readOutput s i j := by
  unfold readOutput
  rw [(body_fixed s).1,(body_fixed s).2.2.2.2.1,body_memory s hTwo]
  apply Complex.ext <;>
    simp [complexWord,Function.update_of_ne (by omega :
      s.indices 23+2*(i*s.indices 0+j) ≠ s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)),
      Function.update_of_ne (by omega :
      s.indices 23+2*(i*s.indices 0+j) ≠ s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)+1),
      Function.update_of_ne (by omega :
      s.indices 23+2*(i*s.indices 0+j)+1 ≠ s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)),
      Function.update_of_ne (by omega :
      s.indices 23+2*(i*s.indices 0+j)+1 ≠ s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)+1)]

theorem columnFold_values (side remaining : ℕ) (s : MachineState)
    (hSide : s.indices 0 = side) (hTwo : s.indices 7 = 2) (hRow : s.indices 4 < side)
    (hRemaining : s.indices 5+remaining = side) (hSep : separated s) :
    ∀ i < side, ∀ j < side,
      readOutput (columnFold remaining s) i j =
        if i = s.indices 4 ∧ s.indices 5 ≤ j then targetValue s i j else readOutput s i j := by
  induction remaining generalizing s with
  | zero =>
      intro i hi j hj
      have hNot : ¬s.indices 5 ≤ j := by omega
      simp [columnFold,readOutput,hNot]
  | succ remaining ih =>
      intro i hi j hj
      have hCol : s.indices 5 < s.indices 0 := by omega
      have hRow' : s.indices 4 < s.indices 0 := by omega
      let next := advanceColumn (bodyResult s)
      have hFix : fixedIndices s next := by
        simpa [next,advanceColumn,fixedIndices] using body_fixed s
      have hNext0 : next.indices 0 = side := hFix.1.trans hSide
      have hNext4 : next.indices 4 = s.indices 4 := by
        simpa [next,advanceColumn] using body_indices s 4 (by decide)
      have hNext5 : next.indices 5 = s.indices 5+1 := by
        simp [next,advanceColumn,body_one,body_indices s 5 (by decide)]
      have hNext7 : next.indices 7 = 2 := by
        simpa [next,advanceColumn] using (body_indices s 7 (by decide)).trans hTwo
      have hSepNext := separated_transfer s next hFix hSep
      have hmNext : ∀ a, inputWord s a → next.memory a = s.memory a :=
        body_input_frame s hTwo hRow' hCol hSep
      have hTarget := targetValue_transfer s next hFix hmNext i j (by omega) (by omega)
      have hRec := ih next hNext0 hNext7 (by omega) (by omega) hSepNext i hi j hj
      change readOutput (columnFold remaining next) i j = _
      rw [hRec]
      simp only [hNext4,hNext5]
      by_cases hI : i = s.indices 4
      · subst i
        by_cases hJ : j = s.indices 5
        · subst j
          simp only [true_and,le_refl,ite_true,show ¬s.indices 5+1 ≤ s.indices 5 by omega,ite_false]
          exact body_readOutput_current s hTwo
        · by_cases hLT : s.indices 5 < j
          · simp only [true_and,show s.indices 5+1 ≤ j by omega,show s.indices 5 ≤ j by omega,ite_true]
            exact hTarget
          · have hDifferent : s.indices 4*s.indices 0+j ≠ s.indices 4*s.indices 0+s.indices 5 := by omega
            simp only [true_and,show ¬s.indices 5+1 ≤ j by omega,show ¬s.indices 5 ≤ j by omega,ite_false]
            exact body_readOutput_other s hTwo _ _ hDifferent
      · have hDifferent : i*s.indices 0+j ≠ s.indices 4*s.indices 0+s.indices 5 := by
          intro he
          exact hI (rowMajor_injective (s.indices 0) i j (s.indices 4) (s.indices 5)
            (by omega) (by omega) hRow' hCol he).1
        simp only [hI,false_and,ite_false]
        exact body_readOutput_other s hTwo i j hDifferent

theorem rowFold_values (side remaining : ℕ) (s : MachineState)
    (hSide : s.indices 0 = side) (hOne : s.indices 1 = 1) (hTwo : s.indices 7 = 2)
    (hRemaining : s.indices 4+remaining = side) (hSep : separated s) :
    ∀ i < side, ∀ j < side,
      readOutput (rowFold side remaining s) i j =
        if s.indices 4 ≤ i then targetValue s i j else readOutput s i j := by
  induction remaining generalizing s with
  | zero =>
      intro i hi j hj
      have hNot : ¬s.indices 4 ≤ i := by omega
      simp [rowFold,readOutput,hNot]
  | succ remaining ih =>
      intro i hi j hj
      have hRow : s.indices 4 < side := by omega
      obtain ⟨tc,hec,htc,hpcC,h5C,h4C,h1C,h7C,hFixC,hSepC,hmC,hiC,hrC⟩ :=
        columnFold_execution side side (resetColumn s) rfl hSide hOne hTwo hRow
          (by simp [resetColumn]) hSep
      let next := advanceRow (columnFold side (resetColumn s))
      have hFix : fixedIndices s next := by
        simpa [next,advanceRow,resetColumn,fixedIndices] using hFixC
      have hNext0 : next.indices 0 = side := hFix.1.trans hSide
      have hNext4 : next.indices 4 = s.indices 4+1 := by
        change (columnFold side (resetColumn s)).indices 4+(columnFold side (resetColumn s)).indices 1 = _
        rw [h4C,h1C];rfl
      have hTarget := targetValue_transfer s next hFix
        (fun a ha => hmC a (hSep a ha)) i j (by omega) (by omega)
      have hRec := ih next hNext0 h1C h7C (by omega) hSepC i hi j hj
      have hColumn := columnFold_values side side (resetColumn s) hSide hTwo hRow
        (by simp [resetColumn]) hSep i hi j hj
      change readOutput (rowFold side remaining next) i j = _
      rw [hRec]
      simp only [hNext4]
      by_cases hLT : s.indices 4 < i
      · simp only [show s.indices 4+1 ≤ i by omega,show s.indices 4 ≤ i by omega,ite_true]
        exact hTarget
      · have hRead : readOutput next i j = readOutput (columnFold side (resetColumn s)) i j := rfl
        simp only [show ¬s.indices 4+1 ≤ i by omega,ite_false]
        rw [hRead,hColumn]
        by_cases hEq : i = s.indices 4
        · subst i
          simp [resetColumn,targetValue,show s.indices 4 ≤ s.indices 4 by omega]
        · have hNot : ¬s.indices 4 ≤ i := by omega
          simp [resetColumn,readOutput,hEq,hNot]

end NLANodewiseCompleteValues

