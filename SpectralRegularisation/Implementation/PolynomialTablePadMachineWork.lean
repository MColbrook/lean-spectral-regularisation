module

public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.PolynomialRecursionFrameMachineWork

@[expose] public section

/-! A fixed finite family of ordinary-table crop/pad calls. Six tables suffice
for a polynomial transform and its two input polynomials; four calls also
canonicalize a returned transform. Absolute addresses stay in Nat registers. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialTablePadMachine

open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialPadCopy (padCopyProgram)

def setupCode (j : ℕ) : Program := [
  .indexAdd 0 1420 1422 1,.indexAdd 1 (1401+2*j) 1422 2,
  .indexAdd 16 (1400+2*j) 1422 3,.indexLiteral 1424 (2*j) 4,
  .indexMul 1424 1420 1424 5,.indexAdd 17 1421 1424 6]

def setupReady (j : ℕ) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 0 (s.indices 1420)
  let ix := Function.update ix 1 (s.indices (1401+2*j))
  let ix := Function.update ix 16 (s.indices (1400+2*j))
  let ix := Function.update ix 1424 (2*j)
  let ix := Function.update ix 1424 (s.indices 1420*(2*j))
  {s with pc := 6,indices := Function.update ix 17 (s.indices 1421+s.indices 1420*(2*j))}

def blockProgram : ℕ → ℕ → Program
  | 0,_ => [.halt]
  | K+1,j => embedProgram (setupCode j) padCopyProgram
      ((blockProgram K (j+1)).map (relocateInstruction 47 .halt)) (.copy 0 0 47)

def beforeNext (j : ℕ) : Program := setupCode j++padCopyProgram.map (relocateInstruction 6 (.copy 0 0 47))

def tablesProgram (K : ℕ) : Program := embedProgram [.indexLiteral 1422 0 1] (blockProgram K 0) [] .halt

theorem setupCode_length (j : ℕ) : (setupCode j).length = 6 := rfl

theorem beforeNext_length (j : ℕ) : (beforeNext j).length = 47 := by
  simp [beforeNext,setupCode_length,NLAPolynomialPadCopy.padCopyProgram_length]

theorem blockProgram_length (K j : ℕ) : (blockProgram K j).length = 47*K+1 := by
  induction K generalizing j with
  | zero => rfl
  | succ K ih =>
    simp [blockProgram,embedProgram,setupCode_length,NLAPolynomialPadCopy.padCopyProgram_length,ih]
    omega

theorem tablesProgram_length (K : ℕ) : (tablesProgram K).length = 47*K+2 := by
  simp [tablesProgram,embedProgram,blockProgram_length]

theorem blockProgram_as_next (K j : ℕ) : blockProgram (K+1) j =
    embedProgram (beforeNext j) (blockProgram K (j+1)) [] .halt := by
  simp [blockProgram,embedProgram,beforeNext,setupCode_length,NLAPolynomialPadCopy.padCopyProgram_length,List.append_assoc]

theorem setupReady_execute (K j : ℕ) (s : MachineState) (hpc : s.pc = 0) (hZero : s.indices 1422 = 0) :
    execute (blockProgram (K+1) j) 6 s = some (setupReady j s) := by
  simp [blockProgram,embedProgram,execute,step,setupCode,setupReady,hpc,hZero,
    show 1400+2*j ≠ 1 by omega]

theorem setupReady_indices (j : ℕ) (s : MachineState) (i : ℕ)
    (hi : 34 ≤ i) (hne : i ≠ 1424) : (setupReady j s).indices i = s.indices i := by
  simp [setupReady,Function.update_of_ne hne,show i ≠ 0 by omega,show i ≠ 1 by omega,
    show i ≠ 16 by omega,show i ≠ 17 by omega]

theorem blockProgram_correct (K j P out : ℕ) (p : ℕ → Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc = 0) (hLimit : j+K ≤ 6)
    (hP : initial.indices 1420 = P) (hOut : initial.indices 1421 = out) (hZero : initial.indices 1422 = 0)
    (hCounts : ∀ r < K, initial.indices (1401+2*(j+r)) ≤ P)
    (hDegrees : ∀ r < K, (p (j+r)).degree < (initial.indices (1401+2*(j+r)) : WithBot ℕ))
    (hBefore : ∀ r < K, initial.indices (1400+2*(j+r))+2*initial.indices (1401+2*(j+r)) ≤ out)
    (hWords : ∀ r < K, ∀ i < initial.indices (1401+2*(j+r)),
      readComplex initial.memory (initial.indices (1400+2*(j+r))) i = (p (j+r)).coeff i) :
    ∃ ticks final, execute (blockProgram K j) ticks initial = some final ∧ Halted (blockProgram K j) final ∧
      final.pc = 47*K ∧
      (∀ r < K, ∀ i < P, readComplex final.memory (out+2*P*(j+r)) i = (p (j+r)).coeff i) ∧
      (∀ x, x < out+2*P*j ∨ out+2*P*(j+K) ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 34 ≤ i → i ≠ 1424 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ K*(19*P+34) := by
  induction K generalizing j initial with
  | zero =>
    refine ⟨0,initial,rfl,?_,by omega,?_,?_,?_,?_,by omega⟩
    · simp [Halted,blockProgram,hpc]
    · intro r hr;omega
    · intro x hx;rfl
    · intro i hi hne;rfl
    · intro i hi;rfl
  | succ K ih =>
    let m := initial.indices (1401+2*j)
    let src := initial.indices (1400+2*j)
    let dst := out+2*P*j
    have hm : m ≤ P := by simpa [m] using hCounts 0 (by omega)
    have hp : (p j).degree < (m : WithBot ℕ) := by simpa [m] using hDegrees 0 (by omega)
    have hsrc : src+2*m ≤ out := by simpa [src,m] using hBefore 0 (by omega)
    obtain ⟨tp,v,ep,sp,pcP,outputP,costP⟩ :=
      NLAPolynomialPadCopy.padCopyProgram_in_caller (setupCode j)
        ((blockProgram K (j+1)).map (relocateInstruction 47 .halt)) (.copy 0 0 47)
        P m src dst (p j) hm (Or.inr (Or.inr (by dsimp [dst];omega)))
        (setupReady j initial) (by simp [setupReady,setupCode_length])
        (by simp [setupReady,hP]) (by simp [setupReady,m]) (by simp [setupReady,src])
        (by simp [setupReady,hP,hOut,dst,Nat.mul_comm,Nat.mul_left_comm])
        (by simpa [setupReady,src,m] using hWords 0 (by omega))
    change execute (blockProgram (K+1) j) tp (setupReady j initial) = some v at ep
    change (blockProgram (K+1) j)[v.pc]? = some (.copy 0 0 47) at sp
    have ixV (i : ℕ) (hi : 34 ≤ i) (hne : i ≠ 1424) : v.indices i = initial.indices i :=
      (outputP.indices i hi).trans (setupReady_indices j initial i hi hne)
    have sourceV (r : ℕ) (hr : r < 6) : v.indices (1400+2*r) = initial.indices (1400+2*r) :=
      ixV _ (by omega) (by omega)
    have countV (r : ℕ) (hr : r < 6) : v.indices (1401+2*r) = initial.indices (1401+2*r) :=
      ixV _ (by omega) (by omega)
    have below (x : ℕ) (hx : x < out) : v.memory x = initial.memory x := by
      exact outputP.memory x (Or.inl (by dsimp [dst];omega))
    have countsNext : ∀ r < K, v.indices (1401+2*((j+1)+r)) ≤ P := by
      intro r hr
      rw [countV _ (by omega)]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hCounts (r+1) (by omega)
    have degreesNext : ∀ r < K, (p ((j+1)+r)).degree < (v.indices (1401+2*((j+1)+r)) : WithBot ℕ) := by
      intro r hr
      rw [countV _ (by omega)]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hDegrees (r+1) (by omega)
    have beforeNextBound : ∀ r < K, v.indices (1400+2*((j+1)+r))+2*v.indices (1401+2*((j+1)+r)) ≤ out := by
      intro r hr
      rw [sourceV _ (by omega),countV _ (by omega)]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hBefore (r+1) (by omega)
    have wordsNext : ∀ r < K, ∀ i < v.indices (1401+2*((j+1)+r)),
        readComplex v.memory (v.indices (1400+2*((j+1)+r))) i = (p ((j+1)+r)).coeff i := by
      intro r hr i hi
      rw [countV _ (by omega)] at hi
      rw [sourceV _ (by omega)]
      have bound := hBefore (r+1) (by omega)
      have bound' : initial.indices (1400+2*((j+1)+r))+2*initial.indices (1401+2*((j+1)+r)) ≤ out := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound
      have hrw := below (initial.indices (1400+2*((j+1)+r))+2*i) (by omega)
      have him := below (initial.indices (1400+2*((j+1)+r))+2*i+1) (by omega)
      have oldWords := hWords (r+1) (by omega) i
        (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi)
      exact (NLAPolynomialPadCopy.readComplex_congr _ i hrw him).trans
        (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using oldWords)
    obtain ⟨tq,u,eq,sq,pcQ,coeffQ,memQ,ixQ,regQ,costQ⟩ :=
      ih (j+1) {v with pc := 0} rfl (by omega)
        ((ixV 1420 (by decide) (by decide)).trans hP)
        ((ixV 1421 (by decide) (by decide)).trans hOut)
        ((ixV 1422 (by decide) (by decide)).trans hZero)
        countsNext degreesNext beforeNextBound wordsNext
    have start : relocateState (beforeNext j).length {v with pc := 0} = {v with pc := 47} := by
      simp [relocateState,beforeNext_length]
    have nextRun := embedProgram_execute (beforeNext j) (blockProgram K (j+1)) [] .halt tq {v with pc := 0} u eq
    rw [start,←blockProgram_as_next] at nextRun
    have nextStop := embedProgram_halt_target (beforeNext j) (blockProgram K (j+1)) [] .halt u sq
    rw [←blockProgram_as_next] at nextStop
    have e0 := NLAScalarTrialSelector.execute_trans _ 6 tp initial _ v (setupReady_execute K j initial hpc hZero) ep
    have e1 := NLAScalarTrialSelector.execute_trans _ (6+tp) 1 initial v _ e0
      (NLAPolynomialRecursionFrameMachine.jump_execute _ v 47 sp)
    have e2 := NLAScalarTrialSelector.execute_trans _ (6+tp+1) tq initial _ _ e1 nextRun
    have endNext : out+2*P*((j+1)+K) = out+2*P*(j+(K+1)) := by ring
    have startNext : out+2*P*(j+1) = dst+2*P := by dsimp [dst];ring
    refine ⟨6+tp+1+tq,relocateState (beforeNext j).length u,e2,nextStop,?_,?_,?_,?_,?_,?_⟩
    · simp [relocateState,beforeNext_length,pcQ]
      omega
    · intro r hr i hi
      cases r with
      | zero =>
        have hrw := memQ (dst+2*i) (Or.inl (by rw [startNext];omega))
        have him := memQ (dst+2*i+1) (Or.inl (by rw [startNext];omega))
        have coeff := outputP.coefficients i hi
        rw [NLANewtonReciprocal.truncate_eq_self m (p j) hp] at coeff
        simpa [relocateState,dst] using (NLAPolynomialPadCopy.readComplex_congr dst i hrw him).trans coeff
      | succ r =>
        simpa [relocateState,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using coeffQ r (by omega) i hi
    · intro x hx
      have hq : x < out+2*P*(j+1) ∨ out+2*P*((j+1)+K) ≤ x := by
        rw [endNext,startNext]
        rcases hx with h|h
        · left;dsimp [dst] at *;omega
        · exact Or.inr h
      have hpMem : x < dst ∨ dst+2*P ≤ x := by
        rcases hx with h|h
        · exact Or.inl h
        · right
          have hle : dst+2*P ≤ out+2*P*(j+(K+1)) := by dsimp [dst];nlinarith
          omega
      exact (memQ x hq).trans (outputP.memory x hpMem)
    · intro i hi hne
      exact (ixQ i hi hne).trans (ixV i hi hne)
    · intro i hi
      exact (regQ i hi).trans (outputP.registers i hi)
    · nlinarith

theorem blockProgram_in_caller (before after : Program) (stop : Instruction)
    (K j P out : ℕ) (p : ℕ → Polynomial ℂ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hLimit : j+K ≤ 6) (hP : initial.indices 1420 = P) (hOut : initial.indices 1421 = out) (hZero : initial.indices 1422 = 0)
    (hCounts : ∀ r < K, initial.indices (1401+2*(j+r)) ≤ P)
    (hDegrees : ∀ r < K, (p (j+r)).degree < (initial.indices (1401+2*(j+r)) : WithBot ℕ))
    (hBefore : ∀ r < K, initial.indices (1400+2*(j+r))+2*initial.indices (1401+2*(j+r)) ≤ out)
    (hWords : ∀ r < K, ∀ i < initial.indices (1401+2*(j+r)),
      readComplex initial.memory (initial.indices (1400+2*(j+r))) i = (p (j+r)).coeff i) :
    ∃ ticks final, execute (embedProgram before (blockProgram K j) after stop) ticks initial = some final ∧
      (embedProgram before (blockProgram K j) after stop)[final.pc]? = some stop ∧ final.pc = before.length+47*K ∧
      (∀ r < K, ∀ i < P, readComplex final.memory (out+2*P*(j+r)) i = (p (j+r)).coeff i) ∧
      (∀ x, x < out+2*P*j ∨ out+2*P*(j+K) ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 34 ≤ i → i ≠ 1424 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ K*(19*P+34) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := blockProgram_correct K j P out p {initial with pc := 0} rfl
    hLimit hP hOut hZero hCounts hDegrees hBefore hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (blockProgram K j) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (blockProgram K j) after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

def zeroReady (s : MachineState) : MachineState :=
  {s with pc := 1,indices := Function.update s.indices 1422 0}

theorem zeroReady_execute (K : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (tablesProgram K) 1 s = some (zeroReady s) := by
  simp [execute,step,tablesProgram,embedProgram,hpc,zeroReady]

theorem tablesProgram_correct (K P out : ℕ) (p : ℕ → Polynomial ℂ)
    (initial : MachineState) (hpc : initial.pc = 0) (hLimit : K ≤ 6)
    (hP : initial.indices 1420 = P) (hOut : initial.indices 1421 = out)
    (hCounts : ∀ r < K, initial.indices (1401+2*r) ≤ P)
    (hDegrees : ∀ r < K, (p r).degree < (initial.indices (1401+2*r) : WithBot ℕ))
    (hBefore : ∀ r < K, initial.indices (1400+2*r)+2*initial.indices (1401+2*r) ≤ out)
    (hWords : ∀ r < K, ∀ i < initial.indices (1401+2*r),
      readComplex initial.memory (initial.indices (1400+2*r)) i = (p r).coeff i) :
    ∃ ticks final, execute (tablesProgram K) ticks initial = some final ∧ Halted (tablesProgram K) final ∧
      final.pc = 47*K+1 ∧
      (∀ r < K, ∀ i < P, readComplex final.memory (out+2*P*r) i = (p r).coeff i) ∧
      (∀ x, x < out ∨ out+2*P*K ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 34 ≤ i → i ≠ 1422 → i ≠ 1424 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ K*(19*P+34)+1 := by
  have sourceMeta (r : ℕ) (hr : r < K) : (zeroReady initial).indices (1400+2*r) = initial.indices (1400+2*r) := by
    simp [zeroReady,show 1400+2*r ≠ 1422 by omega]
  have countMeta (r : ℕ) (hr : r < K) : (zeroReady initial).indices (1401+2*r) = initial.indices (1401+2*r) := by
    simp [zeroReady,show 1401+2*r ≠ 1422 by omega]
  obtain ⟨tb,final,eb,sb,pcB,coeffB,memB,ixB,regB,costB⟩ :=
    blockProgram_in_caller [.indexLiteral 1422 0 1] [] .halt K 0 P out p
      (zeroReady initial) (by simp [zeroReady]) (by simpa using hLimit)
      (by simpa [zeroReady] using hP) (by simpa [zeroReady] using hOut) (by simp [zeroReady])
      (by intro r hr;simpa [countMeta r hr] using hCounts r hr)
      (by intro r hr;simpa [countMeta r hr] using hDegrees r hr)
      (by intro r hr;simpa [sourceMeta r hr,countMeta r hr] using hBefore r hr)
      (by
        intro r hr i hi
        simp only [Nat.zero_add] at hi ⊢
        change i < (zeroReady initial).indices (1401+2*r) at hi
        rw [countMeta r hr] at hi
        change readComplex initial.memory ((zeroReady initial).indices (1400+2*r)) i = (p r).coeff i
        rw [sourceMeta r hr]
        exact hWords r hr i hi)
  change execute (tablesProgram K) tb (zeroReady initial) = some final at eb
  change Halted (tablesProgram K) final at sb
  have run := NLAScalarTrialSelector.execute_trans _ 1 tb initial _ final (zeroReady_execute K initial hpc) eb
  refine ⟨1+tb,final,run,sb,by simpa [Nat.add_comm] using pcB,?_,?_,?_,regB,by omega⟩
  · simpa using coeffB
  · simpa [zeroReady] using memB
  · intro i hi h22 h24
    simpa [zeroReady,Function.update_of_ne h22] using ixB i hi h24

theorem tablesProgram_in_caller (before after : Program) (stop : Instruction)
    (K P out : ℕ) (p : ℕ → Polynomial ℂ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hLimit : K ≤ 6) (hP : initial.indices 1420 = P) (hOut : initial.indices 1421 = out)
    (hCounts : ∀ r < K, initial.indices (1401+2*r) ≤ P)
    (hDegrees : ∀ r < K, (p r).degree < (initial.indices (1401+2*r) : WithBot ℕ))
    (hBefore : ∀ r < K, initial.indices (1400+2*r)+2*initial.indices (1401+2*r) ≤ out)
    (hWords : ∀ r < K, ∀ i < initial.indices (1401+2*r),
      readComplex initial.memory (initial.indices (1400+2*r)) i = (p r).coeff i) :
    ∃ ticks final, execute (embedProgram before (tablesProgram K) after stop) ticks initial = some final ∧
      (embedProgram before (tablesProgram K) after stop)[final.pc]? = some stop ∧ final.pc = before.length+(47*K+1) ∧
      (∀ r < K, ∀ i < P, readComplex final.memory (out+2*P*r) i = (p r).coeff i) ∧
      (∀ x, x < out ∨ out+2*P*K ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 34 ≤ i → i ≠ 1422 → i ≠ 1424 → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ K*(19*P+34)+1 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := tablesProgram_correct K P out p {initial with pc := 0} rfl
    hLimit hP hOut hCounts hDegrees hBefore hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (tablesProgram K) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (tablesProgram K) after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialTablePadMachine
end
