module


public import SpectralRegularisation.Implementation.RootAssemblySelectedChildWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyRecursionFork
open DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential

/-- Depth is zero at an accelerated first call and two at a terminal one. These two ordinary
comparisons enter the child only for a stopped accelerated selector with a nonempty bad set. -/
def gate : Program := [.indexBranchLT 107800 120190 2 1,.indexBranchLT 107800 114013 3 2,.halt]
def fork (kernel : Program) := embedProgram gate kernel [] .halt

def takesChild (s : MachineState) : Prop := ¬s.indices 107800<s.indices 120190 ∧ s.indices 107800<s.indices 114013

theorem enter (kernel : Program) (s o : MachineState) (ok : takesChild s) (t : ℕ)
    (ex : execute kernel t {s with pc:=0}=some o) (hh : Halted kernel o) :
    execute (fork kernel) (2+t) {s with pc:=0}=some (relocateState gate.length o) ∧
      Halted (fork kernel) (relocateState gate.length o) := by
  have go : execute (fork kernel) 2 {s with pc:=0}=some (relocateState gate.length {s with pc:=0}) := by
    simp [execute,step,fork,embedProgram,gate,relocateState,ok.1,ok.2]
  have embedded:=embedProgram_execute gate kernel [] .halt t {s with pc:=0} o ex
  exact ⟨NLAScalarTrialSelector.execute_trans (fork kernel) 2 t _ _ _ go embedded,embedProgram_halt_target gate kernel [] .halt o hh⟩

theorem bypass (kernel : Program) (s : MachineState) (no : ¬takesChild s) :
    ∃ t≤2,execute (fork kernel) t {s with pc:=0}=some {s with pc:=2} ∧ Halted (fork kernel) {s with pc:=2} := by
  by_cases h : s.indices 107800<s.indices 120190
  · exact ⟨1,by decide,by simp [execute,step,fork,embedProgram,gate,h],by simp [Halted,fork,embedProgram,gate]⟩
  · have hb : ¬s.indices 107800<s.indices 114013 := fun hi=>no ⟨h,hi⟩
    exact ⟨2,by decide,by simp [execute,step,fork,embedProgram,gate,h,hb],by simp [Halted,fork,embedProgram,gate]⟩

theorem meaning {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : Result n A δ seed p s) :
    takesChild s ↔ s.indices 120190=0 ∧ 0<s.indices 114013 := by
  have hd:=res.helper_depth
  have flag:=res.flag
  rw [←res.bad] at flag
  by_cases h : n<1048576
  · rw [if_pos h] at flag
    have hdep : s.indices 107800=2 := by simpa [NLARootInitialPhasePolicy.initialDepth,h] using hd
    unfold takesChild
    rw [hdep,flag]
    by_cases zero : s.indices 114013=0 <;> simp [zero] <;> omega
  · have dep : s.indices 107800=0 := by simpa [NLARootInitialPhasePolicy.initialDepth,h] using hd
    unfold takesChild
    rw [dep]
    omega

theorem strict_bound {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : Result n A δ seed p s) (ok : takesChild s) :
    1048576≤n ∧ 0<s.indices 114013 ∧ s.indices 114013≤paperM n 0 ∧
      (s.indices 114013)^1000≤n^947 ∧ s.indices 114013<n := by
  obtain ⟨hf,hb⟩:=(meaning res).mp ok
  have big : 1048576≤n := by
    by_contra! small
    have flag:=res.flag
    rw [if_pos small,←res.bad,if_neg (by omega)] at flag
    omega
  have max_:=res.accelerated_return big hf
  rw [←res.bad] at max_
  have nn : 2≤n := by omega
  have pm : paperM n 0=NLARootPhaseParameters.phaseM n 0 := by
    unfold paperM
    rw [if_neg (by norm_num;omega)]
  have powb:=(NLARootPhaseParameters.phaseM_zero_spec n nn).2.2.1
  rw [←pm] at powb
  have bound:= (pow_le_pow_left₀ (Nat.zero_le _) max_ 1000).trans powb
  have less : n^947<n^1000 := pow_lt_pow_right₀ (by omega : 1<n) (by decide)
  have strict : s.indices 114013<n := by
    by_contra! fl
    exact (not_lt_of_ge ((pow_le_pow_left₀ (Nat.zero_le _) fl 1000).trans bound)) less
  exact ⟨big,hb,max_,bound,strict⟩
end NLARootAssemblyRecursionFork
end
