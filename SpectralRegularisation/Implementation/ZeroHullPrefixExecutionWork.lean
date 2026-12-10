module

/- The actual zero-root prefix: its length is decoded from the stored hull,
   eta is computed by integer powering, and all prefix writes are executed.
   No precomputed zero count, real power, or trace is a machine input. -/
public import SpectralRegularisation.Implementation.ZeroHullPrefixSetupWork
public import SpectralRegularisation.Implementation.RootRadiusEndpointsWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAZeroHullPrefixExecution
open DeterministicSpectralRegularisation NLAZeroHullPrefixControl NLAZeroHullPrefixSetup
open NLARootRadiusNumerics NLARootRadiusEndpoints
open NLARadiusEndpointBlockWriter (fillPairs writerProgram writerProgram_correct)

def ProtectedIndex (r : ℕ) : Prop :=
  8 ≤ r ∧ r ∉ [141,160,161,192,193,194,201,202,3505,3506,3507]

theorem prefixProgram_correct (k m B H L U : ℕ) (hm : 2 ≤ m)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hHull : initial.indices 171 = H) (hM : initial.indices 195 = m)
    (hB : initial.indices 197 = B) (hL : initial.indices 198 = L) (hU : initial.indices 199 = U)
    (hBottomWord : initial.memory H = (k : ℝ)) :
    ∃ ticks final, execute prefixProgram ticks initial = some final ∧ Halted prefixProgram final ∧
      final.pc = 78 ∧ final.indices 3507 = k ∧
      final.memory = fillPairs initial.memory L U 0 k 0 ((1+relativeRadiusError m)*threshold B) ∧
      (∀ r, ProtectedIndex r → final.indices r = initial.indices r) ∧
      (∀ r, 225 ≤ r → final.registers r = initial.registers r) ∧
      ticks ≤ 6*k+11*Nat.clog 2 (k+1)+13*Nat.clog 2 (B+4)+53 := by
  let s0 := returned 0 (loadReady {initial with pc := 0})
  have hRun0 : execute prefixProgram 3 initial = some s0 :=
    execute_call 0 loadSetup (by decide) rfl initial _ hpc 2
      (loadSetup_correct _ rfl).1 (loadSetup_correct _ rfl).2
  have h0Word : s0.memory (s0.indices 5) = (k : ℝ) := by
    simpa [s0,returned,loadReady,hHull] using hBottomWord
  obtain ⟨td,d,heD,hhD,hpcD,htD,hCountD,_hZeroD,_hRealZeroD,_hRealOneD,hMemD,hIxD,hRegD⟩ :=
    NLANaturalDecoder.wordDecoderProgram_correct k {s0 with pc := 0} rfl h0Word
  let s1 := returned 1 d
  have hRun1 : execute prefixProgram (td+1) s0 = some s1 :=
    execute_call 1 NLANaturalDecoder.wordDecoderProgram (by decide) rfl s0 d rfl td heD hhD
  have h1I (r : ℕ) (hr : 8 ≤ r) : s1.indices r = initial.indices r := by
    change d.indices r = _
    rw [hIxD r (by omega)]
    simp [s0,returned,loadReady,Function.update_of_ne (by omega : r ≠ 5),
      Function.update_of_ne (by omega : r ≠ 7)]
  have h1Zero : s1.indices 7 = 0 := by
    change d.indices 7 = 0
    rw [hIxD 7 (by decide)]
    simp [s0,returned,loadReady]
  have h1Memory : s1.memory = initial.memory := hMemD
  let s2 := returned 2 (powerReady {s1 with pc := 0})
  have hRun2 : execute prefixProgram 6 s1 = some s2 :=
    execute_call 2 powerSetup (by decide) rfl s1 _ rfl 5
      (powerSetup_correct _ rfl).1 (powerSetup_correct _ rfl).2
  have h2Input : s2.registers 0 = ((B+3 : ℕ) : ℝ) := by
    simp [s2,returned,powerReady,h1I 197 (by decide),hB]
  have h2Base : s2.registers 5 = (1/2 : ℝ) := by simp [s2,returned,powerReady]
  have h2Count : s2.indices 3507 = k := by
    change s1.indices 1+s1.indices 7 = k
    rw [h1Zero,Nat.add_zero]
    exact hCountD
  have h2Zero : s2.indices 7 = 0 := by simpa [s2,returned,powerReady] using h1Zero
  obtain ⟨tp,p,heP,hhP,hpcP,htP,hEta,_hCountP,_hZeroP,_hRealZeroP,_hRealOneP,hMemP,hIxP,hRegP⟩ :=
    NLAScalarIntegerPower.powerProgram_correct (B+3) {s2 with pc := 0} rfl h2Input
  rw [show B+3+1 = B+4 by omega] at htP
  let s3 := returned 3 p
  have hRun3 : execute prefixProgram (tp+1) s2 = some s3 :=
    execute_call 3 NLAScalarIntegerPower.powerProgram (by decide) rfl s2 p rfl tp heP hhP
  have h3Eta : s3.registers 4 = threshold B := by
    simpa only [s3,returned,h2Base,threshold] using hEta
  have h3Count : s3.indices 3507 = k := (hIxP 3507 (by decide)).trans h2Count
  have h3Zero : s3.indices 7 = 0 := (hIxP 7 (by decide)).trans h2Zero
  have h3I (r : ℕ) (hr : 8 ≤ r) (h5 : r ≠ 3505) (h6 : r ≠ 3506) (h7 : r ≠ 3507) :
      s3.indices r = initial.indices r := by
    change p.indices r = _
    rw [hIxP r (by omega)]
    simpa only [s2,returned,powerReady,Function.update_of_ne h5,
      Function.update_of_ne h6,Function.update_of_ne h7] using h1I r hr
  have h3Memory : s3.memory = initial.memory := hMemP.trans h1Memory
  have h3Registers (r : ℕ) (hr : 225 ≤ r) : s3.registers r = initial.registers r := by
    change p.registers r = _
    rw [hRegP r (by omega)]
    change (powerReady {s1 with pc := 0}).registers r = _
    rw [show (powerReady {s1 with pc := 0}).registers r = s1.registers r by
      simp [powerReady,Function.update_of_ne (by omega : r ≠ 0),Function.update_of_ne (by omega : r ≠ 5)]]
    exact hRegD r (by omega)
  let s4 := returned 4 (enlargeReady {s3 with pc := 0})
  have hRun4 : execute prefixProgram 4 s3 = some s4 :=
    execute_call 4 enlargeSetup (by decide) rfl s3 _ rfl 3
      (enlargeSetup_correct _ rfl).1 (enlargeSetup_correct _ rfl).2
  have h4M : s4.indices 141 = m := by
    simp [s4,returned,enlargeReady,h3Zero,h3I 195 (by decide) (by decide) (by decide) (by decide),hM]
  have h4Low : s4.registers 13 = 0 := by simp [s4,returned,enlargeReady]
  have h4Up : s4.registers 14 = threshold B := by simp [s4,returned,enlargeReady,h3Eta]
  obtain ⟨e,heE,hhE,hpcE,hLowE,hUpE,_hRhoE,_hBetaE,hMemE,hIxE,hRegE⟩ :=
    NLARadiusEnlargementMachine.enlargementProgram_correct m hm {s4 with pc := 0} rfl h4M
  let s5 := returned 5 e
  have hRun5 : execute prefixProgram 10 s4 = some s5 :=
    execute_call 5 NLARadiusEnlargementMachine.enlargementProgram (by decide) rfl s4 e rfl 9 heE hhE
  have h5Low : s5.registers 13 = 0 := by simpa only [s5,returned,h4Low,zero_div] using hLowE
  have h5Up : s5.registers 14 = (1+relativeRadiusError m)*threshold B := by
    simpa only [s5,returned,h4Up,mul_comm] using hUpE
  have h5Count : s5.indices 3507 = k := (congrFun hIxE 3507).trans h3Count
  have h5Zero : s5.indices 7 = 0 := (congrFun hIxE 7).trans h3Zero
  have h5I (r : ℕ) (hr : 8 ≤ r) (h141 : r ≠ 141)
      (h5 : r ≠ 3505) (h6 : r ≠ 3506) (h7 : r ≠ 3507) :
      s5.indices r = initial.indices r := by
    change e.indices r = _
    rw [congrFun hIxE r]
    simpa only [s4,returned,enlargeReady,Function.update_of_ne h141] using h3I r hr h5 h6 h7
  have h5Memory : s5.memory = initial.memory := hMemE.trans h3Memory
  have h5Registers (r : ℕ) (hr : 225 ≤ r) : s5.registers r = initial.registers r := by
    change e.registers r = _
    rw [hRegE r (by simp;omega)]
    simpa only [s4,returned,enlargeReady,Function.update_of_ne (by omega : r ≠ 13),
      Function.update_of_ne (by omega : r ≠ 14)] using h3Registers r hr
  let s6 := returned 6 (writerReady {s5 with pc := 0})
  have hRun6 : execute prefixProgram 3 s5 = some s6 :=
    execute_call 6 writerSetup (by decide) rfl s5 _ rfl 2
      (writerSetup_correct _ rfl).1 (writerSetup_correct _ rfl).2
  have h6Start : s6.indices 160 = 0 := by simp [s6,returned,writerReady]
  have h6End : s6.indices 161 = k := by simp [s6,returned,writerReady,h5Count,h5Zero]
  have h6Left : s6.indices 198 = L := by
    simpa only [s6,returned,writerReady,Function.update_of_ne (by decide : 198 ≠ 160),
      Function.update_of_ne (by decide : 198 ≠ 161)] using
      (h5I 198 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hL
  have h6Right : s6.indices 199 = U := by
    simpa only [s6,returned,writerReady,Function.update_of_ne (by decide : 199 ≠ 160),
      Function.update_of_ne (by decide : 199 ≠ 161)] using
      (h5I 199 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hU
  obtain ⟨w,heW,hhW,hpcW,_hCursorW,_hZeroW,_hOneW,hMemW,hRegW,hIxW⟩ :=
    writerProgram_correct 0 k L U (Nat.zero_le _) {s6 with pc := 0} rfl h6Start h6End h6Left h6Right
  let final := returned 7 w
  have hRun7 : execute prefixProgram (6*k+5) s6 = some final := by
    simpa only [Nat.sub_zero,show 6*k+4+1 = 6*k+5 by omega] using
      execute_call 7 writerProgram (by decide) rfl s6 w rfl (6*(k-0)+4) heW hhW
  have hMemory : final.memory = fillPairs initial.memory L U 0 k 0
      ((1+relativeRadiusError m)*threshold B) := by
    simpa only [final,returned,Nat.sub_zero,s6,writerReady,h5Memory,h5Low,h5Up] using hMemW
  have hIndices (r : ℕ) (hr : ProtectedIndex r) : final.indices r = initial.indices r := by
    simp only [ProtectedIndex,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    change w.indices r = _
    rw [hIxW r (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)]
    simpa only [s6,returned,writerReady,Function.update_of_ne (by tauto : r ≠ 160),
      Function.update_of_ne (by tauto : r ≠ 161)] using
      h5I r hr.1 (by tauto) (by tauto) (by tauto) (by tauto)
  have hFinalCount : final.indices 3507 = k := by
    change w.indices 3507 = k
    rw [hIxW 3507 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simpa only [s6,returned,writerReady,Function.update_of_ne (by decide : 3507 ≠ 160),
      Function.update_of_ne (by decide : 3507 ≠ 161)] using h5Count
  have hRegisters (r : ℕ) (hr : 225 ≤ r) : final.registers r = initial.registers r :=
    (congrFun hRegW r).trans (h5Registers r hr)
  have hTrace : execute prefixProgram (3+(td+1)+6+(tp+1)+4+10+3+(6*k+5)) initial = some final := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,
      hRun0,Option.bind_some,hRun1,Option.bind_some,hRun2,Option.bind_some,hRun3,Option.bind_some,
      hRun4,Option.bind_some,hRun5,Option.bind_some,hRun6,Option.bind_some,hRun7]
  exact ⟨_,final,hTrace,prefix_halted final rfl,rfl,hFinalCount,hMemory,hIndices,hRegisters,by omega⟩

end NLAZeroHullPrefixExecution
end
