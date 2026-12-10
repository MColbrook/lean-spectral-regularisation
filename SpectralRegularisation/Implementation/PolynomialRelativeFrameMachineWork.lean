module

public import SpectralRegularisation.Implementation.NaturalFrameMarshallingWork
public import SpectralRegularisation.Implementation.NaturalStackFramesWork

@[expose] public section

/-! Concrete high-metadata frame marshalling for polynomial recursion.
The absolute stack base remains at1605; the cursor at1590 is relative.
Only the explicit bounded values at1500..1500+F are encoded in memory. -/

noncomputable section
set_option maxRecDepth 16384
namespace NLAPolynomialRelativeFrameMachine

open DeterministicSpectralRegularisation
open NLANaturalFrameMarshalling (metadataCopyProgram)
open NLANaturalStackFrames (pushProgram popProgram)

def pushSetup (F : ℕ) : Instruction := .indexAdd 5 1605 1590 (F+2)
def pushFinish (F : ℕ) : Instruction := .indexSub 1590 5 1605 (4*F+4)
def beforePush (F : ℕ) : Program := (metadataCopyProgram F 1500 8).map (relocateInstruction 0 (pushSetup F))
def afterPushCopy (F : ℕ) : Program := (pushProgram F).map (relocateInstruction (F+2) (pushFinish F))++[.halt]
def pushFrameProgram (F : ℕ) : Program := embedProgram (beforePush F) (pushProgram F) [.halt] (pushFinish F)

def pushReady (F : ℕ) (s : MachineState) : MachineState :=
  {s with pc := F+2,indices := Function.update s.indices 5 (s.indices 1605+s.indices 1590)}
def pushed (F : ℕ) (s : MachineState) : MachineState :=
  {s with pc := 4*F+4,indices := Function.update s.indices 1590 (s.indices 5-s.indices 1605)}

theorem beforePush_length (F : ℕ) : (beforePush F).length = F+2 := by
  simp [beforePush,NLANaturalFrameMarshalling.metadataCopyProgram_length]

theorem pushFrameProgram_length (F : ℕ) : (pushFrameProgram F).length = 4*F+5 := by
  simp [pushFrameProgram,embedProgram,beforePush_length,NLANaturalStackFrames.pushProgram_length]
  omega

theorem pushFrameProgram_as_copy (F : ℕ) :
    pushFrameProgram F = embedProgram [] (metadataCopyProgram F 1500 8) (afterPushCopy F) (pushSetup F) := by
  simp [pushFrameProgram,embedProgram,beforePush,afterPushCopy,NLANaturalFrameMarshalling.metadataCopyProgram_length]

theorem pushReady_execute (F : ℕ) (s : MachineState)
    (hFetch : (pushFrameProgram F)[s.pc]? = some (pushSetup F)) :
    execute (pushFrameProgram F) 1 s = some (pushReady F s) := by
  simp [execute,step,hFetch,pushSetup,pushReady]

theorem pushed_execute (F : ℕ) (s : MachineState)
    (hFetch : (pushFrameProgram F)[s.pc]? = some (pushFinish F)) :
    execute (pushFrameProgram F) 1 s = some (pushed F s) := by
  simp [execute,step,hFetch,pushFinish,pushed]

theorem pushFrame_halted (F : ℕ) (s : MachineState) (hpc : s.pc = 4*F+4) : Halted (pushFrameProgram F) s := by
  have hLen : ((beforePush F)++(pushProgram F).map
      (relocateInstruction (beforePush F).length (pushFinish F))).length = 4*F+4 := by
    simp [beforePush_length,NLANaturalStackFrames.pushProgram_length];omega
  change ((beforePush F)++(pushProgram F).map
    (relocateInstruction (beforePush F).length (pushFinish F))++[.halt])[s.pc]? = some .halt
  rw [hpc,List.getElem?_append_right (by rw [hLen]),hLen,Nat.sub_self]
  rfl

theorem pushFrameProgram_correct (F : ℕ) (hF : F ≤ 64) (initial : MachineState) (hpc : initial.pc = 0) :
    ∃ final, execute (pushFrameProgram F) (4*F+4) initial = some final ∧ Halted (pushFrameProgram F) final ∧
      final.pc = 4*F+4 ∧ final.indices 1590 = initial.indices 1590+F ∧
      (∀ i < F, final.memory (initial.indices 1605+initial.indices 1590+i) = (initial.indices (1500+i) : ℝ)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨
        initial.indices 1605+initial.indices 1590+F ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1590 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨v,ec,sc,pcC,valuesC,ixC,memC,regC⟩ :=
    NLANaturalFrameMarshalling.metadataCopyProgram_in_caller [] (afterPushCopy F) (pushSetup F)
      F 1500 8 initial (by decide) (by decide) (Or.inl (by omega)) (by simpa using hpc)
  rw [←pushFrameProgram_as_copy] at ec sc
  have highC (i : ℕ) (hi : 1500 ≤ i) : v.indices i = initial.indices i :=
    ixC i (Or.inr (by omega)) (by omega)
  obtain ⟨p,ep,sp,pcP,ptrP,wordsP,memP,ixP,regP⟩ :=
    NLANaturalStackFrames.pushProgram_in_caller (beforePush F) [.halt] (pushFinish F)
      F (initial.indices 1605+initial.indices 1590) (pushReady F v)
      (by simp [pushReady,beforePush_length]) (by simp [pushReady,highC 1605 (by decide),highC 1590 (by decide)])
  change execute (pushFrameProgram F) (3*F+1) (pushReady F v) = some p at ep
  change (pushFrameProgram F)[p.pc]? = some (pushFinish F) at sp
  have e1 := pushReady_execute F v sc
  have e2 := pushed_execute F p sp
  have run0 := NLAScalarTrialSelector.execute_trans _ (F+1) 1 initial v _ ec e1
  have run1 := NLAScalarTrialSelector.execute_trans _ (F+1+1) (3*F+1) initial _ p run0 ep
  have run2 := NLAScalarTrialSelector.execute_trans _ (F+1+1+(3*F+1)) 1 initial p _ run1 e2
  have rootP : p.indices 1605 = initial.indices 1605 := by
    simpa [pushReady] using (ixP 1605 (by decide) (by decide)).trans (highC 1605 (by decide))
  refine ⟨pushed F p,?_,pushFrame_halted F _ rfl,rfl,?_,?_,?_,?_,?_⟩
  · have ht : F+1+1+(3*F+1)+1 = 4*F+4 := by omega
    simpa only [ht] using run2
  · change p.indices 5-p.indices 1605 = initial.indices 1590+F
    rw [ptrP,rootP]
    omega
  · intro i hi
    simpa [pushed,pushReady,Function.update_of_ne (by omega : 8+i ≠ 5),valuesC i hi] using wordsP i hi
  · intro x hx
    exact (memP x hx).trans (congrFun memC x)
  · intro i hi hi1590
    simp only [pushed,Function.update_of_ne hi1590]
    rw [ixP i (by omega) (by omega)]
    simpa [pushReady,Function.update_of_ne (by omega : i ≠ 5)] using highC i hi
  · intro i hi
    exact (regP i (by omega)).trans (congrFun regC i)

def popPrefix : Program := [.indexAdd 5 1605 1590 1]
def popFinish (F : ℕ) : Instruction := .indexSub 1590 5 1605 (21*F+6)
def beforeRestore (F : ℕ) : Program := embedProgram popPrefix (popProgram F) [] (popFinish F)
def afterPop (F : ℕ) : Program := (metadataCopyProgram F 8 1500).map (relocateInstruction (21*F+6) .halt)
def popFrameProgram (F : ℕ) : Program := embedProgram (beforeRestore F) (metadataCopyProgram F 8 1500) [] .halt

def popReady (s : MachineState) : MachineState :=
  {s with pc := 1,indices := Function.update s.indices 5 (s.indices 1605+s.indices 1590)}
def restoreReady (F : ℕ) (s : MachineState) : MachineState :=
  {s with pc := 21*F+6,indices := Function.update s.indices 1590 (s.indices 5-s.indices 1605)}

theorem beforeRestore_length (F : ℕ) : (beforeRestore F).length = 21*F+6 := by
  simp [beforeRestore,embedProgram,popPrefix,NLANaturalStackFrames.popProgram_length]

theorem popFrameProgram_length (F : ℕ) : (popFrameProgram F).length = 22*F+8 := by
  simp [popFrameProgram,embedProgram,beforeRestore_length,NLANaturalFrameMarshalling.metadataCopyProgram_length]
  omega

theorem popFrameProgram_as_pop (F : ℕ) :
    popFrameProgram F = embedProgram popPrefix (popProgram F) (afterPop F) (popFinish F) := by
  simp [popFrameProgram,beforeRestore,embedProgram,afterPop,popPrefix,NLANaturalStackFrames.popProgram_length]

theorem popReady_execute (F : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (popFrameProgram F) 1 s = some (popReady s) := by
  rw [popFrameProgram_as_pop]
  simp [execute,step,embedProgram,popPrefix,hpc,popReady]

theorem restoreReady_execute (F : ℕ) (s : MachineState)
    (hFetch : (popFrameProgram F)[s.pc]? = some (popFinish F)) :
    execute (popFrameProgram F) 1 s = some (restoreReady F s) := by
  simp [execute,step,hFetch,popFinish,restoreReady]

theorem popFrameProgram_correct (F B : ℕ) (hF : F ≤ 64) (values : List ℕ)
    (hLength : values.length = F) (hBound : ∀ q ∈ values, q ≤ B)
    (initial : MachineState) (hpc : initial.pc = 0) (hCursor : F ≤ initial.indices 1590)
    (hWords : ∀ i < F, initial.memory (initial.indices 1605+(initial.indices 1590-F)+i) = (values.getD i 0 : ℝ)) :
    ∃ ticks final, execute (popFrameProgram F) ticks initial = some final ∧ Halted (popFrameProgram F) final ∧
      final.pc = 22*F+7 ∧ final.indices 1590 = initial.indices 1590-F ∧ final.memory = initial.memory ∧
      (∀ i < F, final.indices (1500+i) = values.getD i 0) ∧
      (∀ i, 1600 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 11*(F*Nat.clog 2 (B+1))+13*F+7 := by
  let base := initial.indices 1605+(initial.indices 1590-F)
  obtain ⟨tp,v,ep,sp,pcP,costP,ptrP,memP,valuesP,ixP,regP⟩ :=
    NLANaturalStackFrames.popProgram_in_caller popPrefix (afterPop F) (popFinish F)
      F base values (popReady initial) hLength (by simp [popReady,popPrefix])
      (by simp [popReady,base];omega) hWords
  rw [←popFrameProgram_as_pop] at ep sp
  have rootP : v.indices 1605 = initial.indices 1605 := by
    simpa [popReady] using ixP 1605 (by omega)
  obtain ⟨final,ec,sc,pcC,valuesC,ixC,memC,regC⟩ :=
    NLANaturalFrameMarshalling.metadataCopyProgram_in_caller (beforeRestore F) [] .halt
      F 8 1500 (restoreReady F v) (by decide) (by decide) (Or.inr (by omega))
      (by simp [restoreReady,beforeRestore_length])
  change execute (popFrameProgram F) (F+1) (restoreReady F v) = some final at ec
  change Halted (popFrameProgram F) final at sc
  have e0 := popReady_execute F initial hpc
  have e1 := restoreReady_execute F v sp
  have run0 := NLAScalarTrialSelector.execute_trans _ 1 tp initial _ v e0 ep
  have run1 := NLAScalarTrialSelector.execute_trans _ (1+tp) 1 initial v _ run0 e1
  have run2 := NLAScalarTrialSelector.execute_trans _ (1+tp+1) (F+1) initial _ final run1 ec
  have cursor : (restoreReady F v).indices 1590 = initial.indices 1590-F := by
    change v.indices 5-v.indices 1605 = _
    rw [ptrP,rootP]
    dsimp [base]
    omega
  have work : NLANaturalStackFrames.decodeWork values ≤ F*Nat.clog 2 (B+1) := by
    simpa [hLength] using NLANaturalStackFrames.decodeWork_bound values B hBound
  refine ⟨1+tp+1+(F+1),final,run2,sc,?_,?_,memC.trans memP,?_,?_,?_,by omega⟩
  · simp only [beforeRestore_length] at pcC
    omega
  · exact (ixC 1590 (Or.inr (by omega)) (by decide)).trans cursor
  · intro i hi
    have h := valuesC i hi
    have hv : (restoreReady F v).indices (8+i) = values.getD i 0 := by
      simpa [restoreReady,Function.update_of_ne (by omega : 8+i ≠ 1590)] using valuesP i hi
    exact h.trans hv
  · intro i hi
    rw [ixC i (Or.inr (by omega)) (by omega)]
    simp only [restoreReady,Function.update_of_ne (by omega : i ≠ 1590)]
    simpa [popReady,Function.update_of_ne (by omega : i ≠ 5)] using ixP i (by omega)
  · intro i hi
    exact (congrFun regC i).trans (regP i hi)

theorem pushFrameProgram_in_caller (before after : Program) (stop : Instruction)
    (F : ℕ) (hF : F ≤ 64) (initial : MachineState) (hpc : initial.pc = before.length) :
    ∃ final, execute (embedProgram before (pushFrameProgram F) after stop) (4*F+4) initial = some final ∧
      (embedProgram before (pushFrameProgram F) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(4*F+4) ∧ final.indices 1590 = initial.indices 1590+F ∧
      (∀ i < F, final.memory (initial.indices 1605+initial.indices 1590+i) = (initial.indices (1500+i) : ℝ)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨
        initial.indices 1605+initial.indices 1590+F ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1590 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hCursor,hWords,hMem,hIx,hReal⟩ := pushFrameProgram_correct F hF {initial with pc := 0} rfl
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (pushFrameProgram F) after stop (4*F+4) {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before (pushFrameProgram F) after stop final hHalt,
    congrArg (before.length+·) hPc,hCursor,hWords,hMem,hIx,hReal⟩

theorem popFrameProgram_in_caller (before after : Program) (stop : Instruction)
    (F B : ℕ) (hF : F ≤ 64) (values : List ℕ)
    (hLength : values.length = F) (hBound : ∀ q ∈ values, q ≤ B)
    (initial : MachineState) (hpc : initial.pc = before.length) (hCursor : F ≤ initial.indices 1590)
    (hWords : ∀ i < F, initial.memory (initial.indices 1605+(initial.indices 1590-F)+i) = (values.getD i 0 : ℝ)) :
    ∃ ticks final, execute (embedProgram before (popFrameProgram F) after stop) ticks initial = some final ∧
      (embedProgram before (popFrameProgram F) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(22*F+7) ∧ final.indices 1590 = initial.indices 1590-F ∧ final.memory = initial.memory ∧
      (∀ i < F, final.indices (1500+i) = values.getD i 0) ∧
      (∀ i, 1600 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 4 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 11*(F*Nat.clog 2 (B+1))+13*F+7 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hCursor,hMem,hWordsOut,hIx,hReal,hCost⟩ :=
    popFrameProgram_correct F B hF values hLength hBound {initial with pc := 0} rfl hCursor hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (popFrameProgram F) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (popFrameProgram F) after stop final hHalt,
    congrArg (before.length+·) hPc,hCursor,hMem,hWordsOut,hIx,hReal,hCost⟩

end NLAPolynomialRelativeFrameMachine
end
