module

public import SpectralRegularisation.Implementation.PolynomialFirstChildControlWork

@[expose] public section

/-! Actual high-part materialization followed by the bounded-frame child
entry. The ordinary input tables and existing scanned degree are explicit;
no prepared high-part arrays or child execution are inputs. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFirstChildEntry

open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdLift
open NLAPolynomialFirstChildControl (enterProgram cached)

def beforeEntry : Program := NLAPolynomialHalfGcdPrepare.prepareProgram.map (relocateInstruction 0 (.copy 0 0 75))
def firstChildProgram : Program := embedProgram beforeEntry enterProgram [] .halt
def parentMetadata (s : MachineState) (cut i : ℕ) : ℕ :=
  if i = 6 then 1 else if i = 15 then cut else s.indices (1500+i)

theorem beforeEntry_length : beforeEntry.length = 75 := by
  simp [beforeEntry,NLAPolynomialHalfGcdPrepare.prepareProgram_length]

theorem firstChildProgram_length : firstChildProgram.length = 283 := by
  simp [firstChildProgram,embedProgram,beforeEntry_length,NLAPolynomialFirstChildControl.enterProgram_length]

theorem firstChildProgram_as_prepare : firstChildProgram =
    embedProgram [] NLAPolynomialHalfGcdPrepare.prepareProgram
      (enterProgram.map (relocateInstruction 75 .halt)) (.copy 0 0 75) := by
  simp [firstChildProgram,beforeEntry,embedProgram,NLAPolynomialHalfGcdPrepare.prepareProgram_length]

theorem cached_metadata (s : MachineState) (i : ℕ) (hi : i < 31) :
    (cached s).indices (1500+i) = parentMetadata s (s.indices 1283) i := by
  have h6 : (1500+i = 1506) ↔ i = 6 := by omega
  have h15 : (1500+i = 1515) ↔ i = 15 := by omega
  simp [cached,parentMetadata,Function.update_apply,h6,h15,
    show 1500+i ≠ 1606 by omega,show 1500+i ≠ 1610 by omega,
    show 1500+i ≠ 1611 by omega,show 1500+i ≠ 1612 by omega,
    show 1500+i ≠ 1613 by omega,show 1500+i ≠ 1614 by omega,show 1500+i ≠ 1616 by omega]

theorem firstChildProgram_correct (N M fbase gbase W : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hFBefore : fbase+2*N ≤ W) (hGBefore : gbase+2*M ≤ W)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1300 = N) (hM : initial.indices 1301 = M)
    (hFBase : initial.indices 1302 = fbase) (hGBase : initial.indices 1303 = gbase)
    (hW : initial.indices 1304 = W) (hDegree : initial.indices 1130 = f.natDegree)
    (hRelative : initial.indices 1600+initial.indices 1504 = W)
    (hStack : W+2*(N-(f.natDegree+1)/2)+2*(M-(f.natDegree+1)/2) ≤
      initial.indices 1605+initial.indices 1590)
    (hFWords : ∀ i < N, readComplex initial.memory fbase i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory gbase i = g.coeff i) :
    let cut := (f.natDegree+1)/2
    let S := initial.indices 1605+initial.indices 1590
    ∃ ticks final, execute firstChildProgram ticks initial = some final ∧ Halted firstChildProgram final ∧
      final.pc = 282 ∧ final.indices 1500 = N-cut ∧ final.indices 1501 = M-cut ∧
      final.indices 1502 = initial.indices 1504 ∧
      final.indices 1503 = initial.indices 1504+2*(N-cut) ∧
      final.indices 1504 = initial.indices 1504+2*((N-cut)+(M-cut)) ∧
      final.indices 1600+final.indices 1502 = W ∧
      final.indices 1600+final.indices 1503 = W+2*(N-cut) ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧
      final.indices 1590 = initial.indices 1590+39 ∧
      (highPart cut f).degree < ((N-cut : ℕ) : WithBot ℕ) ∧
      (highPart cut g).degree < ((M-cut : ℕ) : WithBot ℕ) ∧
      (∀ i < N-cut, readComplex final.memory W i = (highPart cut f).coeff i) ∧
      (∀ i < M-cut, readComplex final.memory (W+2*(N-cut)) i = (highPart cut g).coeff i) ∧
      (∀ i < N, readComplex final.memory fbase i = f.coeff i) ∧
      (∀ i < M, readComplex final.memory gbase i = g.coeff i) ∧
      (∀ i < 31, final.memory (S+i) = (parentMetadata initial cut i : ℝ)) ∧
      (∀ i < 8, final.memory (S+31+i) = initial.registers (32+i)) ∧
      (∀ x, (x < W ∨ W+2*(N-cut)+2*(M-cut) ≤ x) → (x < S ∨ S+39 ≤ x) →
        final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 → i ≠ 1613 → i ≠ 1614 → i ≠ 1616 →
        final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 3*f.natDegree+11*((N-cut)+(M-cut))+263 := by
  dsimp only
  let cut := (f.natDegree+1)/2
  let S := initial.indices 1605+initial.indices 1590
  obtain ⟨tp,v,ep,sp,pcP,cutP,countF,countG,ptrG,boundF,boundG,wordsF,wordsG,originalF,originalG,memP,ixP,regP,costP⟩ :=
    NLAPolynomialHalfGcdPrepare.prepareProgram_in_caller []
      (enterProgram.map (relocateInstruction 75 .halt)) (.copy 0 0 75)
      N M fbase gbase W f g hf hg hFBefore hGBefore initial (by simpa using hpc)
      hN hM hFBase hGBase hW hDegree hFWords hGWords
  rw [←firstChildProgram_as_prepare] at ep sp
  obtain ⟨final,ee,se,pcE,nE,mE,fE,gE,wE,zerosE,cursorE,natE,realE,memE,ixE,regE⟩ :=
    NLAPolynomialFirstChildControl.enterProgram_in_caller beforeEntry [] .halt
      {v with pc := 75} (by simp [beforeEntry_length])
  change execute firstChildProgram 207 {v with pc := 75} = some final at ee
  change Halted firstChildProgram final at se
  have rootV : v.indices 1605 = initial.indices 1605 := ixP 1605 (by decide)
  have cursorV : v.indices 1590 = initial.indices 1590 := ixP 1590 (by decide)
  have workV : v.indices 1504 = initial.indices 1504 := ixP 1504 (by decide)
  have arenaFinal : final.indices 1600 = initial.indices 1600 :=
    (ixE 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ixP 1600 (by decide))
  have frameMem (x : ℕ) (hx : x < S) : final.memory x = v.memory x := by
    have hv : x < v.indices 1605+v.indices 1590 := by simpa [rootV,cursorV,S] using hx
    exact memE x (Or.inl hv)
  have run0 := NLAScalarTrialSelector.execute_trans _ tp 1 initial v _ ep
    (NLAPolynomialRecursionFrameMachine.jump_execute firstChildProgram v 75 sp)
  have run1 := NLAScalarTrialSelector.execute_trans _ (tp+1) 207 initial _ final run0 ee
  refine ⟨tp+1+207,final,run1,se,?_,?_,?_,?_,?_,?_,?_,?_,zerosE,?_,boundF,boundG,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simpa [beforeEntry_length] using pcE
  · exact nE.trans countF
  · exact mE.trans countG
  · exact fE.trans workV
  · simpa [workV,countF,Nat.mul_comm] using gE
  · simpa [workV,countF,countG,Nat.mul_comm] using wE
  · simpa [arenaFinal,fE,workV] using hRelative
  · rw [arenaFinal,gE,workV,countF]
    simpa [Nat.add_assoc,Nat.mul_comm] using congrArg (·+2*(N-cut)) hRelative
  · simpa [cursorV] using cursorE
  · intro i hi
    have hr := frameMem (W+2*i) (by dsimp [S];omega)
    have him := frameMem (W+2*i+1) (by dsimp [S];omega)
    exact (NLAPolynomialPadCopy.readComplex_congr W i hr him).trans (wordsF i hi)
  · intro i hi
    have hr := frameMem (W+2*(N-cut)+2*i) (by dsimp [S,cut];omega)
    have him := frameMem (W+2*(N-cut)+2*i+1) (by dsimp [S,cut];omega)
    exact (NLAPolynomialPadCopy.readComplex_congr (W+2*(N-cut)) i hr him).trans (wordsG i hi)
  · intro i hi
    have hr := frameMem (fbase+2*i) (by dsimp [S];omega)
    have him := frameMem (fbase+2*i+1) (by dsimp [S];omega)
    exact (NLAPolynomialPadCopy.readComplex_congr fbase i hr him).trans (originalF i hi)
  · intro i hi
    have hr := frameMem (gbase+2*i) (by dsimp [S];omega)
    have him := frameMem (gbase+2*i+1) (by dsimp [S];omega)
    exact (NLAPolynomialPadCopy.readComplex_congr gbase i hr him).trans (originalG i hi)
  · intro i hi
    have h := natE i hi
    simp only [cached_metadata _ i hi] at h
    have metadata : parentMetadata {v with pc := 75} (v.indices 1283) i = parentMetadata initial cut i := by
      simp only [parentMetadata,cutP]
      split_ifs <;> try rfl
      exact ixP (1500+i) (by omega)
    simpa only [rootV,cursorV,metadata] using h
  · intro i hi
    simpa [rootV,cursorV,regP (32+i) (by omega)] using realE i hi
  · intro x hx hy
    exact (memE x (by simpa [rootV,cursorV] using hy)).trans (memP x hx)
  · intro i hi h6 h10 h11 h12 h13 h14 h16
    exact (ixE i hi h6 h10 h11 h12 h13 h14 h16).trans (ixP i (by omega))
  · intro i hi
    exact (regE i hi).trans (regP i (by omega))

theorem firstChildProgram_in_caller (before after : Program) (stop : Instruction) (N M fbase gbase W : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hFBefore : fbase+2*N ≤ W) (hGBefore : gbase+2*M ≤ W)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1300 = N) (hM : initial.indices 1301 = M)
    (hFBase : initial.indices 1302 = fbase) (hGBase : initial.indices 1303 = gbase)
    (hW : initial.indices 1304 = W) (hDegree : initial.indices 1130 = f.natDegree)
    (hRelative : initial.indices 1600+initial.indices 1504 = W)
    (hStack : W+2*(N-(f.natDegree+1)/2)+2*(M-(f.natDegree+1)/2) ≤
      initial.indices 1605+initial.indices 1590)
    (hFWords : ∀ i < N, readComplex initial.memory fbase i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory gbase i = g.coeff i) :
    let cut := (f.natDegree+1)/2
    let S := initial.indices 1605+initial.indices 1590
    ∃ ticks final, execute (embedProgram before firstChildProgram after stop) ticks initial = some final ∧
      (embedProgram before firstChildProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+282 ∧ final.indices 1500 = N-cut ∧ final.indices 1501 = M-cut ∧
      final.indices 1502 = initial.indices 1504 ∧
      final.indices 1503 = initial.indices 1504+2*(N-cut) ∧
      final.indices 1504 = initial.indices 1504+2*((N-cut)+(M-cut)) ∧
      final.indices 1600+final.indices 1502 = W ∧
      final.indices 1600+final.indices 1503 = W+2*(N-cut) ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧
      final.indices 1590 = initial.indices 1590+39 ∧
      (highPart cut f).degree < ((N-cut : ℕ) : WithBot ℕ) ∧
      (highPart cut g).degree < ((M-cut : ℕ) : WithBot ℕ) ∧
      (∀ i < N-cut, readComplex final.memory W i = (highPart cut f).coeff i) ∧
      (∀ i < M-cut, readComplex final.memory (W+2*(N-cut)) i = (highPart cut g).coeff i) ∧
      (∀ i < N, readComplex final.memory fbase i = f.coeff i) ∧
      (∀ i < M, readComplex final.memory gbase i = g.coeff i) ∧
      (∀ i < 31, final.memory (S+i) = (parentMetadata initial cut i : ℝ)) ∧
      (∀ i < 8, final.memory (S+31+i) = initial.registers (32+i)) ∧
      (∀ x, (x < W ∨ W+2*(N-cut)+2*(M-cut) ≤ x) → (x < S ∨ S+39 ≤ x) →
        final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 → i ≠ 1613 → i ≠ 1614 → i ≠ 1616 →
        final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 3*f.natDegree+11*((N-cut)+(M-cut))+263 := by
  dsimp only
  have h := firstChildProgram_correct N M fbase gbase W f g hf hg hFBefore hGBefore
    {initial with pc := 0} rfl hN hM hFBase hGBase hW hDegree hRelative hStack hFWords hGWords
  dsimp only at h
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := h
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before firstChildProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before firstChildProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialFirstChildEntry
end
