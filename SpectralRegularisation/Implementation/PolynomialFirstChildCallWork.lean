module

public import SpectralRegularisation.Implementation.PolynomialFirstChildEntryWork
public import SpectralRegularisation.Implementation.PolynomialFirstReturnWork

@[expose] public section

/-! Charged routing into actual high-part/frame entry, followed by publication
of the computed child's work pointer as the global bump frontier. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
namespace NLAPolynomialFirstChildCall

open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFirstChildEntry (parentMetadata)

attribute [local irreducible] run NLAPolynomialFirstReturn.sequence
  NLAPolynomialFirstChildEntry.firstChildProgram

def routeArguments : List Assignment := [
  .literal 1606 0,.add 1300 1500 1606,.add 1301 1501 1606,
  .add 1302 1600 1502,.add 1303 1600 1503,.add 1304 1600 1504,.add 1130 1510 1606]

def publishArguments : List Assignment := [.literal 1606 0,.add 1601 1504 1606]

def callProgram : Program := sequence (program routeArguments)
  (sequence NLAPolynomialFirstChildEntry.firstChildProgram (program publishArguments))

theorem routeArguments_values (s : MachineState) :
    let v := run routeArguments s
    v.indices 1300 = s.indices 1500 ∧ v.indices 1301 = s.indices 1501 ∧
      v.indices 1302 = s.indices 1600+s.indices 1502 ∧
      v.indices 1303 = s.indices 1600+s.indices 1503 ∧
      v.indices 1304 = s.indices 1600+s.indices 1504 ∧ v.indices 1130 = s.indices 1510 := by
  simp [routeArguments,run,applyAssignment,value,destination]

theorem routeArguments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i) (h6 : i ≠ 1606) :
    (run routeArguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [routeArguments,destination]
  omega

theorem publishArguments_values (s : MachineState) :
    (run publishArguments s).indices 1601 = s.indices 1504 ∧ (run publishArguments s).indices 1606 = 0 := by
  simp [publishArguments,run,applyAssignment,value,destination]

theorem publishArguments_frame (s : MachineState) (i : ℕ) (_hi : 1500 ≤ i)
    (h1 : i ≠ 1601) (h6 : i ≠ 1606) : (run publishArguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [publishArguments,destination]
  omega

theorem callProgram_length : callProgram.length = 294 := by
  simp [callProgram,NLAPolynomialFirstReturn.sequence_length,program_length,routeArguments,publishArguments,
    NLAPolynomialFirstChildEntry.firstChildProgram_length]

theorem callProgram_correct (N M : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0) (hN : initial.indices 1500 = N) (hM : initial.indices 1501 = M)
    (hDegree : initial.indices 1510 = f.natDegree) (hFront : initial.indices 1504 = initial.indices 1601)
    (hFBefore : initial.indices 1502+2*N ≤ initial.indices 1601)
    (hGBefore : initial.indices 1503+2*M ≤ initial.indices 1601)
    (hStack : initial.indices 1600+initial.indices 1601+2*(N-(f.natDegree+1)/2)+2*(M-(f.natDegree+1)/2) ≤
      initial.indices 1605+initial.indices 1590)
    (hFWords : ∀ i < N, readComplex initial.memory (initial.indices 1600+initial.indices 1502) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory (initial.indices 1600+initial.indices 1503) i = g.coeff i) :
    let cut := (f.natDegree+1)/2
    let work := initial.indices 1600+initial.indices 1601
    let stack := initial.indices 1605+initial.indices 1590
    ∃ ticks final, execute callProgram ticks initial = some final ∧ Halted callProgram final ∧ final.pc = 293 ∧
      final.indices 1500 = N-cut ∧ final.indices 1501 = M-cut ∧
      final.indices 1502 = initial.indices 1601 ∧ final.indices 1503 = initial.indices 1601+2*(N-cut) ∧
      final.indices 1504 = initial.indices 1601+2*((N-cut)+(M-cut)) ∧
      final.indices 1601 = initial.indices 1601+2*((N-cut)+(M-cut)) ∧ final.indices 1606 = 0 ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧
      final.indices 1590 = initial.indices 1590+39 ∧
      (∀ i < N-cut, readComplex final.memory work i = (NLAPolynomialHalfGcdLift.highPart cut f).coeff i) ∧
      (∀ i < M-cut, readComplex final.memory (work+2*(N-cut)) i = (NLAPolynomialHalfGcdLift.highPart cut g).coeff i) ∧
      (∀ i < 31, final.memory (stack+i) = (parentMetadata initial cut i : ℝ)) ∧
      (∀ i < 8, final.memory (stack+31+i) = initial.registers (32+i)) ∧
      (∀ x, (x < work ∨ work+2*(N-cut)+2*(M-cut) ≤ x) → (x < stack ∨ stack+39 ≤ x) → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 → i ≠ 1613 → i ≠ 1614 → i ≠ 1616 →
        final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 3*f.natDegree+11*((N-cut)+(M-cut))+274 := by
  dsimp only
  let cut := (f.natDegree+1)/2
  let work := initial.indices 1600+initial.indices 1601
  let stack := initial.indices 1605+initial.indices 1590
  let ready := run routeArguments initial
  obtain ⟨nR,mR,fR,gR,wR,degreeR⟩ := routeArguments_values initial
  have old (i : ℕ) (hi : 1500 ≤ i) (h6 : i ≠ 1606) : ready.indices i = initial.indices i :=
    routeArguments_frame initial i hi h6
  have arenaR : ready.indices 1600 = initial.indices 1600 := old 1600 (by decide) (by decide)
  have workR : ready.indices 1504 = initial.indices 1601 := (old 1504 (by decide) (by decide)).trans hFront
  have stackR : ready.indices 1605+ready.indices 1590 = stack := by
    rw [old 1605 (by decide) (by decide),old 1590 (by decide) (by decide)]
  obtain ⟨te,v,ee,se,pcE,nE,mE,fE,gE,wE,fAbsE,gAbsE,clearE,cursorE,degreeFE,degreeGE,wordsFE,wordsGE,
      originalFE,originalGE,parentE,scalarsE,memE,ixE,regE,costE⟩ :=
    NLAPolynomialFirstChildEntry.firstChildProgram_correct N M
      (initial.indices 1600+initial.indices 1502) (initial.indices 1600+initial.indices 1503) work f g hf hg
      (by dsimp [work];omega) (by dsimp [work];omega) {ready with pc := 0} rfl
      (nR.trans hN) (mR.trans hM) fR gR (by simpa [hFront] using wR) (degreeR.trans hDegree)
      (by rw [arenaR,workR])
      (by rw [stackR];exact hStack)
      (by intro i hi;change readComplex ready.memory _ i = _;rw [show ready.memory = initial.memory from run_memory _ _];exact hFWords i hi)
      (by intro i hi;change readComplex ready.memory _ i = _;rw [show ready.memory = initial.memory from run_memory _ _];exact hGWords i hi)
  let result := run publishArguments {v with pc := 0}
  have published : result.indices 1601 = v.indices 1504 ∧ result.indices 1606 = 0 := publishArguments_values _
  have pointerF : v.indices 1502 = initial.indices 1601 := fE.trans workR
  have pointerG : v.indices 1503 = initial.indices 1601+2*(N-cut) := by simpa only [workR] using gE
  have childWork : v.indices 1504 = initial.indices 1601+2*((N-cut)+(M-cut)) := by simpa only [workR] using wE
  have parentValue (i : ℕ) (hi : i < 31) : parentMetadata {ready with pc := 0} cut i = parentMetadata initial cut i := by
    unfold parentMetadata
    split_ifs <;> first | rfl | exact old (1500+i) (by omega) (by omega)
  obtain ⟨ep,sp,pcP⟩ := program_correct publishArguments {v with pc := 0} rfl
  obtain ⟨er,sr,pcR⟩ := program_correct routeArguments initial hpc
  have tail := sequence_execute NLAPolynomialFirstChildEntry.firstChildProgram (program publishArguments) te 2
    {ready with pc := 0} v result ee se ep sp
  have all := sequence_execute (program routeArguments)
    (sequence NLAPolynomialFirstChildEntry.firstChildProgram (program publishArguments)) 7 (te+1+2)
    initial ready (relocateState NLAPolynomialFirstChildEntry.firstChildProgram.length result) er sr tail.1 tail.2
  refine ⟨7+1+(te+1+2),_,all.1,all.2,?_,?_,?_,?_,?_,?_,published.1.trans childWork,published.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,routeArguments,NLAPolynomialFirstChildEntry.firstChildProgram_length,
      result,run_pc,publishArguments]
  · exact (publishArguments_frame _ 1500 (by decide) (by decide) (by decide)).trans nE
  · exact (publishArguments_frame _ 1501 (by decide) (by decide) (by decide)).trans mE
  · exact (publishArguments_frame _ 1502 (by decide) (by decide) (by decide)).trans pointerF
  · exact (publishArguments_frame _ 1503 (by decide) (by decide) (by decide)).trans pointerG
  · exact (publishArguments_frame _ 1504 (by decide) (by decide) (by decide)).trans childWork
  · intro i hi hi'
    exact (publishArguments_frame _ (1500+i) (by omega) (by omega) (by omega)).trans (clearE i hi hi')
  · exact (publishArguments_frame _ 1590 (by decide) (by decide) (by decide)).trans
      (cursorE.trans (congrArg (·+39) (old 1590 (by decide) (by decide))))
  · simpa only [relocateState,result,run_memory] using wordsFE
  · simpa only [relocateState,result,run_memory] using wordsGE
  · intro i hi
    have h := parentE i hi
    rw [stackR,parentValue i hi] at h
    simpa only [relocateState,result,run_memory] using h
  · intro i hi
    have h := scalarsE i hi
    rw [stackR] at h
    rw [show ready.registers = initial.registers from run_reals _ _] at h
    simpa only [relocateState,result,run_memory,stack] using h
  · intro x hx hs
    change result.memory x = initial.memory x
    rw [show result.memory = v.memory from run_memory _ _]
    exact (memE x hx (by simpa only [stackR] using hs)).trans (congrFun (run_memory routeArguments initial) x)
  · intro i hi h1 h6 h10 h11 h12 h13 h14 h16
    change result.indices i = initial.indices i
    exact (publishArguments_frame _ i (by omega) h1 h6).trans
      ((ixE i hi h6 h10 h11 h12 h13 h14 h16).trans (old i (by omega) h6))
  · intro i hi
    change result.registers i = initial.registers i
    rw [show result.registers = v.registers from run_reals _ _]
    exact (regE i hi).trans (congrFun (run_reals routeArguments initial) i)

theorem callProgram_in_caller (before after : Program) (stop : Instruction) (N M : ℕ)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length) (hN : initial.indices 1500 = N) (hM : initial.indices 1501 = M)
    (hDegree : initial.indices 1510 = f.natDegree) (hFront : initial.indices 1504 = initial.indices 1601)
    (hFBefore : initial.indices 1502+2*N ≤ initial.indices 1601)
    (hGBefore : initial.indices 1503+2*M ≤ initial.indices 1601)
    (hStack : initial.indices 1600+initial.indices 1601+2*(N-(f.natDegree+1)/2)+2*(M-(f.natDegree+1)/2) ≤
      initial.indices 1605+initial.indices 1590)
    (hFWords : ∀ i < N, readComplex initial.memory (initial.indices 1600+initial.indices 1502) i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory (initial.indices 1600+initial.indices 1503) i = g.coeff i) :
    let cut := (f.natDegree+1)/2
    let work := initial.indices 1600+initial.indices 1601
    let stack := initial.indices 1605+initial.indices 1590
    ∃ ticks final, execute (embedProgram before callProgram after stop) ticks initial = some final ∧
      (embedProgram before callProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+293 ∧
      final.indices 1500 = N-cut ∧ final.indices 1501 = M-cut ∧
      final.indices 1502 = initial.indices 1601 ∧ final.indices 1503 = initial.indices 1601+2*(N-cut) ∧
      final.indices 1504 = initial.indices 1601+2*((N-cut)+(M-cut)) ∧
      final.indices 1601 = initial.indices 1601+2*((N-cut)+(M-cut)) ∧ final.indices 1606 = 0 ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧ final.indices 1590 = initial.indices 1590+39 ∧
      (∀ i < N-cut, readComplex final.memory work i = (NLAPolynomialHalfGcdLift.highPart cut f).coeff i) ∧
      (∀ i < M-cut, readComplex final.memory (work+2*(N-cut)) i = (NLAPolynomialHalfGcdLift.highPart cut g).coeff i) ∧
      (∀ i < 31, final.memory (stack+i) = (parentMetadata initial cut i : ℝ)) ∧
      (∀ i < 8, final.memory (stack+31+i) = initial.registers (32+i)) ∧
      (∀ x, (x < work ∨ work+2*(N-cut)+2*(M-cut) ≤ x) → (x < stack ∨ stack+39 ≤ x) → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1601 → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 → i ≠ 1613 → i ≠ 1614 → i ≠ 1616 →
        final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 3*f.natDegree+11*((N-cut)+(M-cut))+274 := by
  dsimp only
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := callProgram_correct N M f g hf hg
    {initial with pc := 0} rfl hN hM hDegree hFront hFBefore hGBefore hStack hFWords hGWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before callProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,embedProgram_halt_target before callProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialFirstChildCall
end
