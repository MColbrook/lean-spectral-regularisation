module

public import SpectralRegularisation.Implementation.FastL1SeedMachineWork

@[expose] public section

/-! The seed loop uses an attained original-label distance, including
coincident points. It never needs an infinity sentinel or extra input. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SeedData
open DeterministicSpectralRegularisation NLAFastL1SeedMachine NLAFastL1Nearest

def other (j : ℕ) : ℕ:=if j<1 then 1 else 0
def seed (memory : ℕ → ℝ) (source j : ℕ) : ℝ:=distance memory source j (other j)

structure Data (n source output j : ℕ) (original : ℕ → ℝ) (s : MachineState) : Prop where
  count : s.indices 114379=n
  source_ptr : s.indices 114001=source
  output_base : s.indices 114300=output
  position : s.indices 114820=j
  source_cur : s.indices 114821=source+2*j
  output_cur : s.indices 114822=output+j
  zero : s.indices 114824=0
  one : s.indices 114825=1
  two : s.indices 114826=2
  real_zero : s.registers 8=0
  bound : j ≤ n
  source_words : ∀ a,a<2*n → s.memory (source+a)=original (source+a)

theorem other_valid (n j : ℕ) (hn : 2 ≤ n) (hj : j<n) : other j<n ∧ other j≠j := by
  by_cases h : j<1
  · simp only [other,if_pos h];omega
  · simp only [other,if_neg h];omega

theorem data_pc {n source output j : ℕ} {original : ℕ → ℝ} {s : MachineState}
    (h : Data n source output j original s) (pc : ℕ) :
    Data n source output j original {s with pc:=pc}:={h with}

theorem row_memory (s : MachineState) :
    (rowState s).memory=Function.update s.memory (s.indices 114822)
      (|s.memory (s.indices 114821)-s.memory (s.indices 114001+2*other (s.indices 114820))|+
       |s.memory (s.indices 114821+1)-s.memory (s.indices 114001+2*other (s.indices 114820)+1)|) := by
  by_cases h : s.indices 114820<1 <;>
    simp [rowState,finishState,absState,readState,selectedState,other,h]

theorem step_memory (n source output j : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (h : Data n source output j original s) (hn : 2 ≤ n) (hj : j<n) :
    (rowState s).memory=Function.update s.memory (output+j) (seed original source j) := by
  have ho:=(other_valid n j hn hj).1
  have hX : s.memory (source+2*j)=original (source+2*j):=h.source_words (2*j) (by omega)
  have hY : s.memory (source+2*j+1)=original (source+2*j+1):=by
    simpa only [Nat.add_assoc] using h.source_words (2*j+1) (by omega)
  have hU : s.memory (source+2*other j)=original (source+2*other j):=h.source_words _ (by omega)
  have hV : s.memory (source+2*other j+1)=original (source+2*other j+1):=by
    simpa only [Nat.add_assoc] using h.source_words (2*other j+1) (by omega)
  rw [row_memory,h.output_cur,h.source_cur,h.source_ptr,h.position,hX,hY,hU,hV]
  rfl

theorem row_indices (s : MachineState) (i : ℕ) (hi : i<114820 ∨ 114828 ≤ i) :
    (rowState s).indices i=s.indices i := by
  simp [rowState,finishState,absState,readState,selectedState,Function.update_of_ne,
    show i≠114820 by omega,show i≠114821 by omega,show i≠114822 by omega,
    show i≠114823 by omega,show i≠114827 by omega]

theorem row_registers (s : MachineState) (i : ℕ) (hi : 9 ≤ i) :
    (rowState s).registers i=s.registers i := by
  simp [rowState,finishState,absState,readState,selectedState,Function.update_of_ne,
    show i≠0 by omega,show i≠1 by omega,show i≠2 by omega,show i≠3 by omega,
    show i≠4 by omega,show i≠5 by omega,show i≠6 by omega,show i≠7 by omega]

theorem step_data (n source output j : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (h : Data n source output j original s) (hn : 2 ≤ n) (hj : j<n)
    (hSep : output+n ≤ source ∨ source+2*n ≤ output) :
    Data n source output (j+1) original (rowState s) := by
  have hm:=step_memory n source output j original s h hn hj
  have hSource : ∀ a,a<2*n → (rowState s).memory (source+a)=original (source+a):=by
    intro a ha
    rw [hm,Function.update_of_ne (show source+a≠output+j by omega)]
    exact h.source_words a ha
  refine {
    count:=(row_indices s _ (by decide)).trans h.count
    source_ptr:=(row_indices s _ (by decide)).trans h.source_ptr
    output_base:=(row_indices s _ (by decide)).trans h.output_base
    position:=?_
    source_cur:=?_
    output_cur:=?_
    zero:=?_
    one:=?_
    two:=?_
    real_zero:=?_
    bound:=by omega
    source_words:=hSource}
  all_goals simp [rowState,finishState,absState,readState,selectedState,h.position,h.source_cur,h.output_cur,
    h.zero,h.one,h.two,h.real_zero,Nat.mul_add,Nat.add_assoc]

end NLAFastL1SeedData
end
