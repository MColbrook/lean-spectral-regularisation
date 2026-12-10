module

public import SpectralRegularisation.Implementation.PolynomialRelativeFrameMachineWork
public import SpectralRegularisation.Implementation.PolynomialScalarFrameMachineWork

@[expose] public section

/-! Complete mixed natural/real frame operations for polynomial recursion.
Every natural and scalar save/restore is executed by the fixed component code. -/

noncomputable section
set_option maxRecDepth 16384
namespace NLAPolynomialRecursionFrameMachine

open DeterministicSpectralRegularisation
open NLAPolynomialRelativeFrameMachine (pushFrameProgram popFrameProgram)
open NLAPolynomialScalarFrameMachine (saveProgram restoreProgram)

def beforeScalar (F : ℕ) : Program := (pushFrameProgram F).map (relocateInstruction 0 (.copy 0 0 (4*F+5)))
def afterNatural (F : ℕ) : Program := saveProgram.map (relocateInstruction (4*F+5) .halt)
def pushProgram (F : ℕ) : Program := embedProgram (beforeScalar F) saveProgram [] .halt
def beforeNatural : Program := restoreProgram.map (relocateInstruction 0 (.copy 0 0 30))
def afterScalar (F : ℕ) : Program := (popFrameProgram F).map (relocateInstruction 30 .halt)
def popProgram (F : ℕ) : Program := embedProgram beforeNatural (popFrameProgram F) [] .halt

theorem beforeScalar_length (F : ℕ) : (beforeScalar F).length = 4*F+5 := by
  simp [beforeScalar,NLAPolynomialRelativeFrameMachine.pushFrameProgram_length]

theorem pushProgram_length (F : ℕ) : (pushProgram F).length = 4*F+36 := by
  simp [pushProgram,embedProgram,beforeScalar_length,NLAPolynomialScalarFrameMachine.saveProgram_length]

theorem pushProgram_as_natural (F : ℕ) :
    pushProgram F = embedProgram [] (pushFrameProgram F) (afterNatural F) (.copy 0 0 (4*F+5)) := by
  simp [pushProgram,embedProgram,beforeScalar,afterNatural,NLAPolynomialRelativeFrameMachine.pushFrameProgram_length]

theorem beforeNatural_length : beforeNatural.length = 30 := by
  simp [beforeNatural,NLAPolynomialScalarFrameMachine.restoreProgram_length]

theorem popProgram_length (F : ℕ) : (popProgram F).length = 22*F+38 := by
  simp [popProgram,embedProgram,beforeNatural_length,NLAPolynomialRelativeFrameMachine.popFrameProgram_length]
  omega

theorem popProgram_as_scalar (F : ℕ) :
    popProgram F = embedProgram [] restoreProgram (afterScalar F) (.copy 0 0 30) := by
  simp [popProgram,embedProgram,beforeNatural,afterScalar,NLAPolynomialScalarFrameMachine.restoreProgram_length]

theorem jump_execute (code : Program) (s : MachineState) (target : ℕ)
    (hFetch : code[s.pc]? = some (.copy 0 0 target)) :
    execute code 1 s = some {s with pc := target} := by
  simp [execute,step,hFetch]

theorem pushProgram_correct (F : ℕ) (hF : F ≤ 64) (initial : MachineState) (hpc : initial.pc = 0) :
    ∃ final, execute (pushProgram F) (4*F+35) initial = some final ∧ Halted (pushProgram F) final ∧
      final.pc = 4*F+35 ∧ final.indices 1590 = initial.indices 1590+F+8 ∧
      (∀ i < F, final.memory (initial.indices 1605+initial.indices 1590+i) = (initial.indices (1500+i) : ℝ)) ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+F+i) = initial.registers (32+i)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨
        initial.indices 1605+initial.indices 1590+F+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨v,en,sn,pcN,cursorN,wordsN,memN,ixN,regN⟩ :=
    NLAPolynomialRelativeFrameMachine.pushFrameProgram_in_caller [] (afterNatural F) (.copy 0 0 (4*F+5))
      F hF initial (by simpa using hpc)
  rw [←pushProgram_as_natural] at en sn
  have rootN : v.indices 1605 = initial.indices 1605 := ixN 1605 (by decide) (by decide)
  obtain ⟨final,es,ss,pcS,cursorS,wordsS,memS,ixS,regS⟩ :=
    NLAPolynomialScalarFrameMachine.saveProgram_in_caller (beforeScalar F) [] .halt
      {v with pc := 4*F+5} (by simp [beforeScalar_length])
  change execute (pushProgram F) 30 {v with pc := 4*F+5} = some final at es
  change Halted (pushProgram F) final at ss
  have ej := jump_execute (pushProgram F) v (4*F+5) sn
  have run0 := NLAScalarTrialSelector.execute_trans _ (4*F+4) 1 initial v _ en ej
  have run1 := NLAScalarTrialSelector.execute_trans _ (4*F+4+1) 30 initial _ final run0 es
  refine ⟨final,?_,ss,?_,?_,?_,?_,?_,?_,?_⟩
  · have ht : 4*F+4+1+30 = 4*F+35 := by omega
    simpa only [ht] using run1
  · simp only [beforeScalar_length] at pcS
    omega
  · simpa [cursorN] using cursorS
  · intro i hi
    have hMem := memS (initial.indices 1605+initial.indices 1590+i) (Or.inl (by simp [rootN,cursorN];omega))
    exact hMem.trans (wordsN i hi)
  · intro i hi
    have h := wordsS i hi
    have hReal : v.registers (32+i) = initial.registers (32+i) := regN (32+i) (by omega)
    simpa [rootN,cursorN,Nat.add_assoc,hReal] using h
  · intro x hx
    have hS := memS x (by simpa [rootN,cursorN,Nat.add_assoc] using
      (show x < initial.indices 1605+initial.indices 1590+F ∨
        initial.indices 1605+initial.indices 1590+F+8 ≤ x from by rcases hx with h|h <;> omega))
    exact hS.trans (memN x (by rcases hx with h|h <;> omega))
  · intro i hi
    exact (ixS i (by omega) (by omega) (by omega)).trans (ixN i (by omega) (by omega))
  · intro i hi
    exact (regS i hi).trans (regN i (by omega))

theorem popProgram_correct (F B : ℕ) (hF : F ≤ 64) (values : List ℕ) (scalars : ℕ → ℝ)
    (hLength : values.length = F) (hBound : ∀ q ∈ values, q ≤ B)
    (initial : MachineState) (hpc : initial.pc = 0) (hCursor : F+8 ≤ initial.indices 1590)
    (hNaturals : ∀ i < F, initial.memory (initial.indices 1605+(initial.indices 1590-(F+8))+i) = (values.getD i 0 : ℝ))
    (hScalars : ∀ i < 8, initial.memory (initial.indices 1605+initial.indices 1590-8+i) = scalars i) :
    ∃ ticks final, execute (popProgram F) ticks initial = some final ∧ Halted (popProgram F) final ∧
      final.pc = 22*F+37 ∧ final.indices 1590 = initial.indices 1590-(F+8) ∧ final.memory = initial.memory ∧
      (∀ i < F, final.indices (1500+i) = values.getD i 0) ∧
      (∀ i < 8, final.registers (32+i) = scalars i) ∧
      (∀ i, 1600 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → (i < 32 ∨ 40 ≤ i) → final.registers i = initial.registers i) ∧
      ticks ≤ 11*(F*Nat.clog 2 (B+1))+13*F+37 := by
  obtain ⟨v,es,ss,pcS,cursorS,memS,wordsS,ixS,regS⟩ :=
    NLAPolynomialScalarFrameMachine.restoreProgram_in_caller [] (afterScalar F) (.copy 0 0 30)
      initial (by simpa using hpc) (by omega)
  rw [←popProgram_as_scalar] at es ss
  have rootS : v.indices 1605 = initial.indices 1605 := ixS 1605 (by decide) (by decide) (by decide) (by decide)
  have valuesS : ∀ i < F, v.memory (v.indices 1605+(v.indices 1590-F)+i) = (values.getD i 0 : ℝ) := by
    intro i hi
    rw [memS,rootS,cursorS]
    have hSub : initial.indices 1590-8-F = initial.indices 1590-(F+8) := by omega
    simpa [hSub] using hNaturals i hi
  obtain ⟨tn,final,en,sn,pcN,cursorN,memN,valuesN,ixN,regN,costN⟩ :=
    NLAPolynomialRelativeFrameMachine.popFrameProgram_in_caller beforeNatural [] .halt
      F B hF values hLength hBound {v with pc := 30} (by simp [beforeNatural_length])
      (by simp [cursorS];omega) valuesS
  change execute (popProgram F) tn {v with pc := 30} = some final at en
  change Halted (popProgram F) final at sn
  have ej := jump_execute (popProgram F) v 30 ss
  have run0 := NLAScalarTrialSelector.execute_trans _ 29 1 initial v _ es ej
  have run1 := NLAScalarTrialSelector.execute_trans _ (29+1) tn initial _ final run0 en
  refine ⟨29+1+tn,final,run1,sn,?_,?_,memN.trans memS,valuesN,?_,?_,?_,by omega⟩
  · simp only [beforeNatural_length] at pcN
    omega
  · rw [cursorN,cursorS]
    omega
  · intro i hi
    exact (regN (32+i) (by omega)).trans ((wordsS i hi).trans (hScalars i hi))
  · intro i hi
    exact (ixN i hi).trans (ixS i (by omega) (by omega) (by omega) (by omega))
  · intro i hi hout
    exact (regN i (by omega)).trans (regS i hi hout)

theorem pushProgram_in_caller (before after : Program) (stop : Instruction)
    (F : ℕ) (hF : F ≤ 64) (initial : MachineState) (hpc : initial.pc = before.length) :
    ∃ final, execute (embedProgram before (pushProgram F) after stop) (4*F+35) initial = some final ∧
      (embedProgram before (pushProgram F) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(4*F+35) ∧ final.indices 1590 = initial.indices 1590+F+8 ∧
      (∀ i < F, final.memory (initial.indices 1605+initial.indices 1590+i) = (initial.indices (1500+i) : ℝ)) ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+F+i) = initial.registers (32+i)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨
        initial.indices 1605+initial.indices 1590+F+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hCursor,hNWords,hRWords,hMem,hIx,hReal⟩ := pushProgram_correct F hF {initial with pc := 0} rfl
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (pushProgram F) after stop (4*F+35) {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before (pushProgram F) after stop final hHalt,
    congrArg (before.length+·) hPc,hCursor,hNWords,hRWords,hMem,hIx,hReal⟩

theorem popProgram_in_caller (before after : Program) (stop : Instruction)
    (F B : ℕ) (hF : F ≤ 64) (values : List ℕ) (scalars : ℕ → ℝ)
    (hLength : values.length = F) (hBound : ∀ q ∈ values, q ≤ B)
    (initial : MachineState) (hpc : initial.pc = before.length) (hCursor : F+8 ≤ initial.indices 1590)
    (hNaturals : ∀ i < F, initial.memory (initial.indices 1605+(initial.indices 1590-(F+8))+i) = (values.getD i 0 : ℝ))
    (hScalars : ∀ i < 8, initial.memory (initial.indices 1605+initial.indices 1590-8+i) = scalars i) :
    ∃ ticks final, execute (embedProgram before (popProgram F) after stop) ticks initial = some final ∧
      (embedProgram before (popProgram F) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(22*F+37) ∧ final.indices 1590 = initial.indices 1590-(F+8) ∧ final.memory = initial.memory ∧
      (∀ i < F, final.indices (1500+i) = values.getD i 0) ∧
      (∀ i < 8, final.registers (32+i) = scalars i) ∧
      (∀ i, 1600 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → (i < 32 ∨ 40 ≤ i) → final.registers i = initial.registers i) ∧
      ticks ≤ 11*(F*Nat.clog 2 (B+1))+13*F+37 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hCursorOut,hMem,hNWords,hRWords,hIx,hReal,hCost⟩ :=
    popProgram_correct F B hF values scalars hLength hBound {initial with pc := 0} rfl hCursor hNaturals hScalars
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (popProgram F) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (popProgram F) after stop final hHalt,
    congrArg (before.length+·) hPc,hCursorOut,hMem,hNWords,hRWords,hIx,hReal,hCost⟩

end NLAPolynomialRecursionFrameMachine
end
