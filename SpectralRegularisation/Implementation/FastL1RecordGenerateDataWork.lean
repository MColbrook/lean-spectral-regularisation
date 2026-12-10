module

public import SpectralRegularisation.Implementation.FastL1RecordGenerateMachineWork
public import SpectralRegularisation.Implementation.FastL1RecordGenerateMathWork

@[expose] public section

/-! Ordinary paired-source and loop-counter invariant. Source words and
original Nat-cast labels are derived by the executed generation loop.
The only arena premise is disjointness of its source/output spans. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordGenerateData
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordGenerateMachine NLAFastL1RecordGenerateMath

structure Data (n source destination j : ℕ) (sx sy : ℝ) (original : ℕ → ℝ) (s : MachineState) : Prop where
  count : s.indices 114800=n
  position : s.indices 114803=j
  source_cur : s.indices 114804=source+2*j
  output_cur : s.indices 114805=destination+3*j
  one : s.indices 114806=1
  two : s.indices 114807=2
  three : s.indices 114808=3
  original_label : s.registers 1=(j:ℝ)
  real_one : s.registers 5=1
  sign_x : s.registers 20=sx
  sign_y : s.registers 21=sy
  bound : j ≤ n
  source_words : ∀ a,a<2*n → s.memory (source+a)=original (source+a)

theorem data_pc {n source destination j : ℕ} {sx sy : ℝ} {original : ℕ → ℝ} {s : MachineState}
    (h : Data n source destination j sx sy original s) (pc : ℕ) :
    Data n source destination j sx sy original {s with pc:=pc}:={h with}

theorem row_memory (xOrder : Bool) (s : MachineState) :
    (rowState xOrder s).memory=writeRows s.memory (s.indices 114805)
      [recordFor xOrder (s.registers 20*s.memory (s.indices 114804))
        (s.registers 21*s.memory (s.indices 114804+1)) (s.registers 1)] := by
  cases xOrder <;> simp [rowState,advanceState,storeState,computeState,readState,recordFor,
    writeRows,recordsWords,words,key_mk,label_mk,payload_mk,NLARealMergeMemory.writeList]

theorem step_memory (xOrder : Bool) (n source destination j : ℕ) (sx sy : ℝ)
    (original : ℕ → ℝ) (s : MachineState) (h : Data n source destination j sx sy original s)
    (hj : j<n) :
    (rowState xOrder s).memory=writeRows s.memory (destination+3*j)
      [makeRecord xOrder original source sx sy j] := by
  have hX : s.memory (s.indices 114804)=original (source+2*j):=by
    rw [h.source_cur]
    exact h.source_words (2*j) (by omega)
  have hY : s.memory (s.indices 114804+1)=original (source+2*j+1):=by
    rw [h.source_cur]
    simpa only [Nat.add_assoc] using h.source_words (2*j+1) (by omega)
  have hm:=row_memory xOrder s
  rw [h.output_cur,h.sign_x,h.sign_y,h.original_label,hX,hY] at hm
  exact hm

theorem step_data (xOrder : Bool) (n source destination j : ℕ) (sx sy : ℝ)
    (original : ℕ → ℝ) (s : MachineState) (h : Data n source destination j sx sy original s)
    (hj : j<n) (hSep : destination+3*n ≤ source ∨ source+2*n ≤ destination) :
    Data n source destination (j+1) sx sy original (rowState xOrder s) := by
  have hMem:=step_memory xOrder n source destination j sx sy original s h hj
  have hSource : ∀ a,a<2*n → (rowState xOrder s).memory (source+a)=original (source+a):=by
    intro a ha
    rw [hMem,writeRows_outside s.memory (destination+3*j) [makeRecord xOrder original source sx sy j]
      (source+a) (by simp only [List.length_singleton];omega)]
    exact h.source_words a ha
  refine {
    count:=?_
    position:=?_
    source_cur:=?_
    output_cur:=?_
    one:=?_
    two:=?_
    three:=?_
    original_label:=?_
    real_one:=?_
    sign_x:=?_
    sign_y:=?_
    bound:=by omega
    source_words:=hSource}
  all_goals cases xOrder <;> simp [rowState,advanceState,storeState,computeState,readState,
    h.count,h.position,h.source_cur,h.output_cur,h.one,h.two,h.three,h.original_label,h.real_one,h.sign_x,h.sign_y,
    Nat.mul_add,Nat.add_assoc,Nat.cast_add]

end NLAFastL1RecordGenerateData
end
