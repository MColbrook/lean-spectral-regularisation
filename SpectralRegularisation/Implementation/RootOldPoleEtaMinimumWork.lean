module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsDataWork

@[expose] public section

/-! Source-first scalar boundary approved by Root. Exact fixed code computes
eta and min(r,eta); positivity proves its actual division guard. Only the
seven reserved REAL indices change. All Nat and memory are untouched. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleEtaMinimum
open DeterministicSpectralRegularisation

def eta (initial : MachineState) : ℝ := initial.registers 90000/
  ((2:ℝ)^30*(initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ))

def denominator (initial : MachineState) : ℝ :=
  (2:ℝ)^30*(initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ)

structure Result (initial final : MachineState) : Prop where
  memory : final.memory=initial.memory
  indices : final.indices=initial.indices
  reals : ∀ i,i ≠ 106120 → (i < 106170 ∨ 106176 ≤ i) → final.registers i=initial.registers i
  eta_value : final.registers 106175=eta initial
  h_value : final.registers 106120=min (initial.registers 106180) (eta initial)
  eta_positive : 0 < eta initial
  h_positive : 0 < final.registers 106120
  h_le_r : final.registers 106120 ≤ initial.registers 106180
  h_le_eta : final.registers 106120 ≤ eta initial
  h_lt_one : initial.registers 90000 ≤ 1 → final.registers 106120 < 1

def etaMinimumProgram : Program := [
  .indexToReal 106170 0 1,.indexToReal 106171 91010 2,
  .literal 106172 1073741824 3,
  .mul 106173 106170 106170 4,.mul 106174 106173 106171 5,
  .mul 106175 106172 106174 6,.div 106175 90000 106175 7,
  .branchLT 106180 106175 8 9,.copy 106120 106180 10,
  .copy 106120 106175 10,.halt]

def prepared (s : MachineState) : MachineState :=
  {s with
    pc:=7
    registers:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.registers
        106170 (s.indices 0:ℝ)) 106171 (s.indices 91010:ℝ)) 106172 1073741824)
        106173 ((s.indices 0:ℝ)*(s.indices 0:ℝ)))
        106174 (((s.indices 0:ℝ)*(s.indices 0:ℝ))*(s.indices 91010:ℝ)))
        106175 (eta s)}

def finished (s : MachineState) : MachineState :=
  {prepared s with
    pc:=10
    registers:=Function.update (prepared s).registers 106120 (min (s.registers 106180) (eta s))}

theorem denominator_positive (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hL : 1 ≤ initial.indices 91010) : 0 < denominator initial := by
  have hnr : 0 < (initial.indices 0:ℝ) := by exact_mod_cast (show 0 < initial.indices 0 by omega)
  have hLr : 0 < (initial.indices 91010:ℝ) := by exact_mod_cast (show 0 < initial.indices 91010 by omega)
  exact mul_pos (mul_pos (by norm_num) (pow_pos hnr 2)) hLr

theorem denominator_ge_two (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hL : 1 ≤ initial.indices 91010) : (2:ℝ) ≤ denominator initial := by
  have hnr : (1:ℝ) ≤ initial.indices 0 := by exact_mod_cast hn
  have hLr : (1:ℝ) ≤ initial.indices 91010 := by exact_mod_cast hL
  have hn2 : (1:ℝ) ≤ (initial.indices 0:ℝ)^2 := by nlinarith
  have hm : (1:ℝ) ≤ (initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ) := by
    have h:=mul_le_mul_of_nonneg_left hLr (show 0 ≤ (initial.indices 0:ℝ)^2 by positivity)
    have h':(initial.indices 0:ℝ)^2 ≤ (initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ) := by
      simpa only [mul_one] using h
    exact hn2.trans h'
  have hc : (2:ℝ) ≤ (2:ℝ)^30 := by norm_num
  calc
    (2:ℝ) ≤ (2:ℝ)^30 := hc
    _ ≤ (2:ℝ)^30*((initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ)) := by
      have h:=mul_le_mul_of_nonneg_left hm (show 0 ≤ (2:ℝ)^30 by positivity)
      simpa only [mul_one] using h
    _ = denominator initial := by unfold denominator;ring

theorem eta_positive (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hL : 1 ≤ initial.indices 91010) (hd : 0 < initial.registers 90000) : 0 < eta initial :=
  div_pos hd (denominator_positive initial hn hL)

theorem eta_lt_one (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hL : 1 ≤ initial.indices 91010) (hu : initial.registers 90000 ≤ 1) : eta initial < 1 := by
  change initial.registers 90000/denominator initial < 1
  apply (div_lt_iff₀ (denominator_positive initial hn hL)).2
  have h:=denominator_ge_two initial hn hL
  nlinarith

theorem program_length : etaMinimumProgram.length=11 := by decide

theorem program_halted (s : MachineState) : Halted etaMinimumProgram (finished s) := by rfl

theorem prepare_execute (initial : MachineState) (hp : initial.pc=0)
    (hn : 1 ≤ initial.indices 0) (hL : 1 ≤ initial.indices 91010) :
    execute etaMinimumProgram 7 initial=some (prepared initial) := by
  classical
  have hPow : (2:ℝ)^30=(1073741824:ℝ) := by norm_num
  have hD : (1073741824:ℝ)*(((initial.indices 0:ℝ)*(initial.indices 0:ℝ))*(initial.indices 91010:ℝ)) ≠ 0 := by
    have h:denominator initial ≠ 0 := (denominator_positive initial hn hL).ne'
    simpa only [denominator,hPow,pow_two,mul_assoc] using h
  simp only [mul_assoc] at hD
  simp [execute,step,etaMinimumProgram,hp,prepared,eta,hPow,pow_two,mul_assoc,hD]

theorem branch_execute (initial : MachineState) :
    execute etaMinimumProgram 2 (prepared initial)=some (finished initial) := by
  classical
  by_cases h : initial.registers 106180 < eta initial
  · simp [execute,step,etaMinimumProgram,prepared,finished,h,min_eq_left (le_of_lt h)]
  · simp [execute,step,etaMinimumProgram,prepared,finished,h,min_eq_right (le_of_not_gt h)]

theorem finished_reals (s : MachineState) (i : ℕ) (hi : i ≠ 106120)
    (hout : i < 106170 ∨ 106176 ≤ i) : (finished s).registers i=s.registers i := by
  have h170 : i ≠ 106170 := by omega
  have h171 : i ≠ 106171 := by omega
  have h172 : i ≠ 106172 := by omega
  have h173 : i ≠ 106173 := by omega
  have h174 : i ≠ 106174 := by omega
  have h175 : i ≠ 106175 := by omega
  simp [finished,prepared,Function.update_of_ne hi,Function.update_of_ne h170,
    Function.update_of_ne h171,Function.update_of_ne h172,Function.update_of_ne h173,
    Function.update_of_ne h174,Function.update_of_ne h175]

theorem etaMinimumProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 1 ≤ initial.indices 0) (hL : 1 ≤ initial.indices 91010)
    (hd : 0 < initial.registers 90000) (hr : 0 < initial.registers 106180) :
    ∃ final,execute etaMinimumProgram 9 initial=some final ∧ Halted etaMinimumProgram final ∧
      final.pc=10 ∧ Result initial final := by
  have hPrepare:=prepare_execute initial hp hn hL
  have hBranch:=branch_execute initial
  have he : execute etaMinimumProgram 9 initial=some (finished initial) := by
    rw [show 9=7+2 by decide,execute_add,hPrepare,Option.bind_some]
    exact hBranch
  have hEta:=eta_positive initial hn hL hd
  have hValue : (finished initial).registers 106120=min (initial.registers 106180) (eta initial) := by
    simp [finished]
  refine ⟨finished initial,he,program_halted initial,rfl,?_⟩
  refine {
    memory:=rfl
    indices:=rfl
    reals:=finished_reals initial
    eta_value:=by simp [finished,prepared]
    h_value:=hValue
    eta_positive:=hEta
    h_positive:=?_
    h_le_r:=?_
    h_le_eta:=?_
    h_lt_one:=?_}
  · rw [hValue];exact lt_min hr hEta
  · rw [hValue];exact min_le_left _ _
  · rw [hValue];exact min_le_right _ _
  · intro hu
    rw [hValue]
    exact lt_of_le_of_lt (min_le_right _ _) (eta_lt_one initial hn hL hu)

theorem exists_fixed_eta_minimum :
    ∃ p : Program,p.length=11 ∧
      ∀ initial : MachineState,initial.pc=0 → 1 ≤ initial.indices 0 → 1 ≤ initial.indices 91010 →
        0 < initial.registers 90000 → 0 < initial.registers 106180 →
        ∃ final,execute p 9 initial=some final ∧ Halted p final ∧
          final.pc=10 ∧ Result initial final := by
  exact ⟨etaMinimumProgram,program_length,etaMinimumProgram_correct⟩

end NLARootOldPoleEtaMinimum
end
