module

public import SpectralRegularisation.Implementation.RootComplexPairMixProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootComplexPairMix
open DeterministicSpectralRegularisation

def cell (mem : ℕ → ℝ) (base stride i : ℕ) : ℂ :=
  ⟨mem (base+stride*i),mem (base+stride*i+1)⟩

structure CellSeparated (n a b stride : ℕ) : Prop where
  injective : ∀i, i < n → ∀j, j < n → ∀u, u < 2 → ∀v, v < 2 →
    a+stride*i+u=a+stride*j+v → i=j ∧ u=v
  injective_right : ∀i, i < n → ∀j, j < n → ∀u, u < 2 → ∀v, v < 2 →
    b+stride*i+u=b+stride*j+v → i=j ∧ u=v
  cross : ∀i, i < n → ∀j, j < n → ∀u, u < 2 → ∀v, v < 2 →
    a+stride*i+u ≠ b+stride*j+v

def prefixMemory (mem : ℕ → ℝ) (c : ℕ → ℝ) (a b stride : ℕ) : ℕ → (ℕ → ℝ)
  | 0 => mem
  | j+1 =>
      let x:=mixFirst c (cell mem a stride j) (cell mem b stride j)
      let y:=mixSecond c (cell mem a stride j) (cell mem b stride j)
      writeFour (prefixMemory mem c a b stride j) (a+stride*j) (b+stride*j)
        x.re x.im y.re y.im

theorem writeFour_outside (mem : ℕ → ℝ) (a b address : ℕ)
    (x0 x1 y0 y1 : ℝ) (h0 : address ≠ a) (h1 : address ≠ a+1)
    (h2 : address ≠ b) (h3 : address ≠ b+1) :
    writeFour mem a b x0 x1 y0 y1 address=mem address := by
  simp [writeFour,Function.update_apply,h0,h1,h2,h3]

theorem writeFour_left (mem : ℕ → ℝ) (a b : ℕ) (x0 x1 y0 y1 : ℝ)
    (h00 : a ≠ b) (h01 : a ≠ b+1) (h10 : a+1 ≠ b) (h11 : a+1 ≠ b+1) :
    cell (writeFour mem a b x0 x1 y0 y1) a 0 0=⟨x0,x1⟩ := by
  apply Complex.ext <;> simp [cell,writeFour,Function.update_apply,h00,h01,h10,h11]

theorem writeFour_right (mem : ℕ → ℝ) (a b : ℕ) (x0 x1 y0 y1 : ℝ) :
    cell (writeFour mem a b x0 x1 y0 y1) b 0 0=⟨y0,y1⟩ := by
  apply Complex.ext <;> simp [cell,writeFour,Function.update_apply]

theorem prefixMemory_outside (mem c : ℕ → ℝ) (a b stride j address : ℕ)
    (hA : ∀i, i < j → ∀u, u < 2 → address ≠ a+stride*i+u)
    (hB : ∀i, i < j → ∀u, u < 2 → address ≠ b+stride*i+u) :
    prefixMemory mem c a b stride j address=mem address := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [prefixMemory,writeFour_outside]
    · exact ih (fun i hi => hA i (by omega)) (fun i hi => hB i (by omega))
    · simpa using hA j (by omega) 0 (by decide)
    · exact hA j (by omega) 1 (by decide)
    · simpa using hB j (by omega) 0 (by decide)
    · exact hB j (by omega) 1 (by decide)

theorem prefixMemory_unwritten (mem c : ℕ → ℝ) (a b stride n j i : ℕ)
    (sep : CellSeparated n a b stride) (hj : j ≤ i) (hi : i < n) :
    cell (prefixMemory mem c a b stride j) a stride i=cell mem a stride i ∧
    cell (prefixMemory mem c a b stride j) b stride i=cell mem b stride i := by
  have hA : ∀u, u < 2 → prefixMemory mem c a b stride j (a+stride*i+u)=mem (a+stride*i+u) := by
    intro u hu
    apply prefixMemory_outside
    · intro q hq v hv heq
      have := (sep.injective i hi q (by omega) u hu v hv heq).1
      omega
    · intro q hq v hv
      exact sep.cross i hi q (by omega) u hu v hv
  have hB : ∀u, u < 2 → prefixMemory mem c a b stride j (b+stride*i+u)=mem (b+stride*i+u) := by
    intro u hu
    apply prefixMemory_outside
    · intro q hq v hv heq
      exact sep.cross q (by omega) i hi v hv u hu heq.symm
    · intro q hq v hv heq
      have := (sep.injective_right i hi q (by omega) u hu v hv heq).1
      omega
  constructor <;> apply Complex.ext
  · simpa [cell] using hA 0 (by decide)
  · simpa [cell] using hA 1 (by decide)
  · simpa [cell] using hB 0 (by decide)
  · simpa [cell] using hB 1 (by decide)

theorem writeFour_away_cells (mem : ℕ → ℝ) (a b stride n i j : ℕ)
    (sep : CellSeparated n a b stride) (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (x0 x1 y0 y1 : ℝ) :
    cell (writeFour mem (a+stride*j) (b+stride*j) x0 x1 y0 y1) a stride i=cell mem a stride i ∧
    cell (writeFour mem (a+stride*j) (b+stride*j) x0 x1 y0 y1) b stride i=cell mem b stride i := by
  have hA : ∀u, u < 2 → writeFour mem (a+stride*j) (b+stride*j) x0 x1 y0 y1 (a+stride*i+u)=mem (a+stride*i+u) := by
    intro u hu
    apply writeFour_outside
    · intro heq
      have := (sep.injective i hi j hj u hu 0 (by decide) (by simpa using heq)).1
      exact hne this
    · intro heq
      exact hne (sep.injective i hi j hj u hu 1 (by decide) heq).1
    · simpa using sep.cross i hi j hj u hu 0 (by decide)
    · exact sep.cross i hi j hj u hu 1 (by decide)
  have hB : ∀u, u < 2 → writeFour mem (a+stride*j) (b+stride*j) x0 x1 y0 y1 (b+stride*i+u)=mem (b+stride*i+u) := by
    intro u hu
    apply writeFour_outside
    · intro heq
      exact sep.cross j hj i hi 0 (by decide) u hu (by simpa using heq.symm)
    · intro heq
      exact sep.cross j hj i hi 1 (by decide) u hu heq.symm
    · intro heq
      exact hne (sep.injective_right i hi j hj u hu 0 (by decide) (by simpa using heq)).1
    · intro heq
      exact hne (sep.injective_right i hi j hj u hu 1 (by decide) heq).1
  constructor <;> apply Complex.ext
  · simpa [cell] using hA 0 (by decide)
  · simpa [cell] using hA 1 (by decide)
  · simpa [cell] using hB 0 (by decide)
  · simpa [cell] using hB 1 (by decide)

theorem prefixMemory_written (mem c : ℕ → ℝ) (a b stride n j i : ℕ)
    (sep : CellSeparated n a b stride) (hj : j ≤ n) (hi : i < j) :
    cell (prefixMemory mem c a b stride j) a stride i=
      mixFirst c (cell mem a stride i) (cell mem b stride i) ∧
    cell (prefixMemory mem c a b stride j) b stride i=
      mixSecond c (cell mem a stride i) (cell mem b stride i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i=j
    · subst i
      have h0:=sep.cross j (by omega) j (by omega)
      have hL:=writeFour_left (prefixMemory mem c a b stride j) (a+stride*j) (b+stride*j)
        (mixFirst c (cell mem a stride j) (cell mem b stride j)).re
        (mixFirst c (cell mem a stride j) (cell mem b stride j)).im
        (mixSecond c (cell mem a stride j) (cell mem b stride j)).re
        (mixSecond c (cell mem a stride j) (cell mem b stride j)).im
        (by simpa using h0 0 (by decide) 0 (by decide))
        (by simpa using h0 0 (by decide) 1 (by decide))
        (by simpa using h0 1 (by decide) 0 (by decide))
        (h0 1 (by decide) 1 (by decide))
      have hR:=writeFour_right (prefixMemory mem c a b stride j) (a+stride*j) (b+stride*j)
        (mixFirst c (cell mem a stride j) (cell mem b stride j)).re
        (mixFirst c (cell mem a stride j) (cell mem b stride j)).im
        (mixSecond c (cell mem a stride j) (cell mem b stride j)).re
        (mixSecond c (cell mem a stride j) (cell mem b stride j)).im
      constructor
      · simpa [prefixMemory,cell] using hL
      · simpa [prefixMemory,cell] using hR
    · have hprev:=ih (by omega) (by omega)
      have haway:=writeFour_away_cells (prefixMemory mem c a b stride j) a b stride n i j
        sep (by omega) (by omega) heq
        (mixFirst c (cell mem a stride j) (cell mem b stride j)).re
        (mixFirst c (cell mem a stride j) (cell mem b stride j)).im
        (mixSecond c (cell mem a stride j) (cell mem b stride j)).re
        (mixSecond c (cell mem a stride j) (cell mem b stride j)).im
      exact ⟨haway.1.trans hprev.1,haway.2.trans hprev.2⟩

end NLARootComplexPairMix
end
