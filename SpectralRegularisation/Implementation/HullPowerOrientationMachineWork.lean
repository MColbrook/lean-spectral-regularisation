module

public import SpectralRegularisation.Implementation.ScalarIntegerPowerWork
public import SpectralRegularisation.Implementation.TropicalRadiusComparisonWork
public import SpectralRegularisation.Implementation.UpperHullGeometryWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAHullPowerOrientationMachine

open DeterministicSpectralRegularisation NLAScalarIntegerPower NLATropicalRadiusComparison NLAUpperHullGeometry

def firstPrefix : Program := [.indexSub 163 162 161 1,.indexToReal 0 163 2,.copy 5 225 3]
def secondSetup : Program := [.indexSub 164 161 160 26,.indexToReal 0 164 27,.copy 5 227 28]
def thirdSetup : Program := [.indexSub 165 162 160 51,.indexToReal 0 165 52,.copy 5 226 53]
def flagAfter : Program := [.literal 230 0 77,.literal 230 1 77,.halt]

def secondAfter : Program := thirdSetup ++ powerProgram.map
  (relocateInstruction 53 (.branchLT 228 4 75 76)) ++ flagAfter

def firstAfter : Program := secondSetup ++ powerProgram.map
  (relocateInstruction 28 (.mul 228 228 4 50)) ++ secondAfter

/-- The actual chord test uses three ordinary integer powers. Norm-square
    words225/226/227 and abscissae160/161/162 are ordinary inputs. -/
def orientationProgram : Program := embedProgram firstPrefix powerProgram firstAfter (.copy 228 4 25)

def secondBefore : Program := firstPrefix ++ powerProgram.map
  (relocateInstruction 3 (.copy 228 4 25)) ++ secondSetup

def thirdBefore : Program := secondBefore ++ powerProgram.map
  (relocateInstruction 28 (.mul 228 228 4 50)) ++ thirdSetup

theorem secondBefore_length : secondBefore.length = 28 := by decide
theorem thirdBefore_length : thirdBefore.length = 53 := by decide
theorem orientationProgram_length : orientationProgram.length = 78 := by decide

theorem orientationProgram_as_second : orientationProgram =
    embedProgram secondBefore powerProgram secondAfter (.mul 228 228 4 50) := by rfl

theorem orientationProgram_as_third : orientationProgram =
    embedProgram thirdBefore powerProgram flagAfter (.branchLT 228 4 75 76) := by rfl

def firstReady (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update s.indices 163 (s.indices 162-s.indices 161)
    registers := Function.update (Function.update s.registers 0 ((s.indices 162-s.indices 161 : ℕ) : ℝ))
      5 (s.registers 225)}

theorem firstReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute orientationProgram 3 s = some (firstReady s) := by
  simp [execute,step,orientationProgram,firstPrefix,embedProgram,hpc,firstReady]

def secondReady (s : MachineState) : MachineState :=
  {s with
    pc := 28
    indices := Function.update s.indices 164 (s.indices 161-s.indices 160)
    registers := Function.update (Function.update (Function.update s.registers 228 (s.registers 4))
      0 ((s.indices 161-s.indices 160 : ℕ) : ℝ)) 5 (s.registers 227)}

theorem secondReady_execute (s : MachineState) (hpc : s.pc = 24)
    (hFetch : orientationProgram[s.pc]? = some (.copy 228 4 25)) :
    execute orientationProgram 4 s = some (secondReady s) := by
  let started : MachineState := {s with pc := 25,registers := Function.update s.registers 228 (s.registers 4)}
  have hFirst : execute orientationProgram 1 s = some started := by simp [execute,step,hFetch,started]
  have hRest : execute orientationProgram 3 started = some (secondReady s) := by
    simp [execute,step,orientationProgram,embedProgram,List.getElem?_append,powerProgram_length,
      firstPrefix,firstAfter,secondSetup,started,secondReady]
  rw [show 4 = 1+3 by decide,execute_add,hFirst,Option.bind_some]
  exact hRest

def thirdReady (s : MachineState) : MachineState :=
  {s with
    pc := 53
    indices := Function.update s.indices 165 (s.indices 162-s.indices 160)
    registers := Function.update (Function.update (Function.update s.registers 228 (s.registers 228*s.registers 4))
      0 ((s.indices 162-s.indices 160 : ℕ) : ℝ)) 5 (s.registers 226)}

theorem thirdReady_execute (s : MachineState) (hpc : s.pc = 49)
    (hFetch : orientationProgram[s.pc]? = some (.mul 228 228 4 50)) :
    execute orientationProgram 4 s = some (thirdReady s) := by
  let started : MachineState := {s with pc := 50,registers := Function.update s.registers 228 (s.registers 228*s.registers 4)}
  have hFirst : execute orientationProgram 1 s = some started := by simp [execute,step,hFetch,started]
  have hRest : execute orientationProgram 3 started = some (thirdReady s) := by
    rw [orientationProgram_as_second]
    simp [execute,step,embedProgram,List.getElem?_append,secondBefore_length,powerProgram_length,
      secondAfter,thirdSetup,started,thirdReady]
  rw [show 4 = 1+3 by decide,execute_add,hFirst,Option.bind_some]
  exact hRest

def flaggedState (s : MachineState) : MachineState :=
  {s with pc := 77,registers := Function.update s.registers 230 (if s.registers 228 < s.registers 4 then 0 else 1)}

theorem flaggedState_execute (s : MachineState) (hpc : s.pc = 74)
    (hFetch : orientationProgram[s.pc]? = some (.branchLT 228 4 75 76)) :
    execute orientationProgram 2 s = some (flaggedState s) := by
  by_cases h : s.registers 228 < s.registers 4
  · have hFirst : execute orientationProgram 1 s = some {s with pc := 75} := by simp [execute,step,hFetch,h]
    rw [show 2 = 1+1 by decide,execute_add,hFirst,Option.bind_some,orientationProgram_as_third]
    simp [execute,step,embedProgram,List.getElem?_append,thirdBefore_length,powerProgram_length,
      flagAfter,flaggedState,h]

  · have hFirst : execute orientationProgram 1 s = some {s with pc := 76} := by simp [execute,step,hFetch,h]
    rw [show 2 = 1+1 by decide,execute_add,hFirst,Option.bind_some,orientationProgram_as_third]
    simp [execute,step,embedProgram,List.getElem?_append,thirdBefore_length,powerProgram_length,
      flagAfter,flaggedState,h]

theorem orientationProgram_correct (i j k : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hI : initial.indices 160 = i) (hJ : initial.indices 161 = j) (hK : initial.indices 162 = k) :
    ∃ steps final, execute orientationProgram steps initial = some final ∧ Halted orientationProgram final ∧
      final.pc = 77 ∧ final.registers 4 = initial.registers 226^(k-i) ∧
      final.registers 228 = initial.registers 225^(k-j)*initial.registers 227^(j-i) ∧
      final.registers 230 =
        (if initial.registers 225^(k-j)*initial.registers 227^(j-i) < initial.registers 226^(k-i) then 0 else 1) ∧
      final.memory = initial.memory ∧
      (∀ a, 5 ≤ a → a ≠ 163 → a ≠ 164 → a ≠ 165 → final.indices a = initial.indices a) ∧
      (∀ a, 6 ≤ a → a ≠ 228 → a ≠ 230 → final.registers a = initial.registers a) ∧
      steps ≤ 13*(Nat.clog 2 (k-j+1)+Nat.clog 2 (j-i+1)+Nat.clog 2 (k-i+1))+43 := by
  have hStart := firstReady_execute initial hpc
  obtain ⟨t1,s1,hRun1,hStop1,hPc1,hCost1,hPow1,hQ1,hFuel1,hR01,hR11,hMem1,hIx1,hReg1⟩ :=
    powerProgram_in_caller firstPrefix firstAfter (.copy 228 4 25) (k-j) (firstReady initial) rfl
      (by simp [firstReady,hK,hJ])
  change execute orientationProgram t1 (firstReady initial) = some s1 at hRun1
  change orientationProgram[s1.pc]? = some (.copy 228 4 25) at hStop1
  have hPc24 : s1.pc = 24 := by simpa [firstPrefix] using hPc1
  have hBridge1 := secondReady_execute s1 hPc24 hStop1
  have hFirstIx (a : ℕ) (ha : 5 ≤ a) (ha163 : a ≠ 163) : s1.indices a = initial.indices a := by
    rw [hIx1 a ha]
    simp [firstReady,Function.update_of_ne ha163]
  have hFirstReg (a : ℕ) (ha : 6 ≤ a) : s1.registers a = initial.registers a := by
    rw [hReg1 a (by omega)]
    simp [firstReady,Function.update_of_ne (by omega : a ≠ 0),Function.update_of_ne (by omega : a ≠ 5)]
  have hPower1 : s1.registers 4 = initial.registers 225^(k-j) := by simpa [firstReady] using hPow1
  have hWord2 : (secondReady s1).registers 0 = ((j-i : ℕ) : ℝ) := by
    simp [secondReady,hFirstIx 161 (by omega) (by omega),hFirstIx 160 (by omega) (by omega),hJ,hI]
  obtain ⟨t2,s2,hRun2,hStop2,hPc2,hCost2,hPow2,hQ2,hFuel2,hR02,hR12,hMem2,hIx2,hReg2⟩ :=
    powerProgram_in_caller secondBefore secondAfter (.mul 228 228 4 50) (j-i) (secondReady s1)
      (by simp [secondReady,secondBefore_length]) hWord2
  rw [← orientationProgram_as_second] at hRun2 hStop2
  have hPc49 : s2.pc = 49 := by simpa [secondBefore_length] using hPc2
  have hBridge2 := thirdReady_execute s2 hPc49 hStop2
  have hSecondIx (a : ℕ) (ha : 5 ≤ a) (ha163 : a ≠ 163) (ha164 : a ≠ 164) :
      s2.indices a = initial.indices a := by
    rw [hIx2 a ha]
    simp only [secondReady,Function.update_of_ne ha164]
    exact hFirstIx a ha ha163
  have hSecondReg (a : ℕ) (ha : 6 ≤ a) (ha228 : a ≠ 228) : s2.registers a = initial.registers a := by
    rw [hReg2 a (by omega)]
    simp only [secondReady,Function.update_of_ne (by omega : a ≠ 0),
      Function.update_of_ne (by omega : a ≠ 5),Function.update_of_ne ha228]
    exact hFirstReg a ha
  have hPower2 : s2.registers 4 = initial.registers 227^(j-i) := by
    simpa [secondReady,hFirstReg 227 (by omega)] using hPow2
  have hSaved2 : s2.registers 228 = initial.registers 225^(k-j) := by
    simpa [secondReady] using (hReg2 228 (by omega)).trans hPower1
  have hWord3 : (thirdReady s2).registers 0 = ((k-i : ℕ) : ℝ) := by
    simp [thirdReady,hSecondIx 162 (by omega) (by omega) (by omega),
      hSecondIx 160 (by omega) (by omega) (by omega),hK,hI]
  obtain ⟨t3,s3,hRun3,hStop3,hPc3,hCost3,hPow3,hQ3,hFuel3,hR03,hR13,hMem3,hIx3,hReg3⟩ :=
    powerProgram_in_caller thirdBefore flagAfter (.branchLT 228 4 75 76) (k-i) (thirdReady s2)
      (by simp [thirdReady,thirdBefore_length]) hWord3
  rw [← orientationProgram_as_third] at hRun3 hStop3
  have hPc74 : s3.pc = 74 := by simpa [thirdBefore_length] using hPc3
  have hFinish := flaggedState_execute s3 hPc74 hStop3
  have hPower3 : s3.registers 4 = initial.registers 226^(k-i) := by
    simpa [thirdReady,hSecondReg 226 (by omega) (by omega)] using hPow3
  have hSaved3 : s3.registers 228 = initial.registers 225^(k-j)*initial.registers 227^(j-i) := by
    simpa [thirdReady,hSaved2,hPower2] using hReg3 228 (by omega)
  have hTrace : execute orientationProgram (3+t1+4+t2+4+t3+2) initial = some (flaggedState s3) := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,
      hStart,Option.bind_some,hRun1,Option.bind_some,hBridge1,Option.bind_some,hRun2,Option.bind_some,
      hBridge2,Option.bind_some,hRun3,Option.bind_some]
    exact hFinish
  refine ⟨3+t1+4+t2+4+t3+2,flaggedState s3,hTrace,?_,rfl,?_,?_,?_,
    hMem3.trans (hMem2.trans hMem1),?_,?_,by omega⟩
  · rw [orientationProgram_as_third]
    simp [Halted,flaggedState,embedProgram,List.getElem?_append,thirdBefore_length,powerProgram_length,flagAfter]
  · simpa [flaggedState] using hPower3
  · simpa [flaggedState] using hSaved3
  · simp [flaggedState,hPower3,hSaved3]
  · intro a ha ha163 ha164 ha165
    change s3.indices a = initial.indices a
    rw [hIx3 a ha]
    simp only [thirdReady,Function.update_of_ne ha165]
    exact hSecondIx a ha ha163 ha164
  · intro a ha ha228 ha230
    simp only [flaggedState,Function.update_of_ne ha230]
    rw [hReg3 a (by omega)]
    simp only [thirdReady,Function.update_of_ne (by omega : a ≠ 0),
      Function.update_of_ne (by omega : a ≠ 5),Function.update_of_ne ha228]
    exact hSecondReg a ha ha228

theorem orientationProgram_in_caller (before after : Program) (stop : Instruction)
    (i j k : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hI : initial.indices 160 = i) (hJ : initial.indices 161 = j) (hK : initial.indices 162 = k) :
    ∃ steps final, execute (embedProgram before orientationProgram after stop) steps initial = some final ∧
      (embedProgram before orientationProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+77 ∧ final.registers 4 = initial.registers 226^(k-i) ∧
      final.registers 228 = initial.registers 225^(k-j)*initial.registers 227^(j-i) ∧
      final.registers 230 =
        (if initial.registers 225^(k-j)*initial.registers 227^(j-i) < initial.registers 226^(k-i) then 0 else 1) ∧
      final.memory = initial.memory ∧
      (∀ a, 5 ≤ a → a ≠ 163 → a ≠ 164 → a ≠ 165 → final.indices a = initial.indices a) ∧
      (∀ a, 6 ≤ a → a ≠ 228 → a ≠ 230 → final.registers a = initial.registers a) ∧
      steps ≤ 13*(Nat.clog 2 (k-j+1)+Nat.clog 2 (j-i+1)+Nat.clog 2 (k-i+1))+43 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hPower,hProduct,hFlag,hMem,hIx,hReg,ht⟩ :=
    orientationProgram_correct i j k {initial with pc := 0} rfl hI hJ hK
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before orientationProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before orientationProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hPower,hProduct,hFlag,hMem,hIx,hReg,ht⟩

/-- The half-log norm-square height equals the source log-modulus height.
    This mathematical vertex definition is never evaluated by an instruction. -/
def logVertex (index : ℕ) (square : ℝ) : Vertex := (index,Real.log square/2)

theorem logVertex_normSq (index : ℕ) (z : ℂ) :
    logVertex index (Complex.normSq z) = (index,Real.log ‖z‖) := by
  norm_num [logVertex,Complex.normSq_eq_norm_sq,Real.log_pow]

theorem removable_power_iff (i j k : ℕ) (hij : i < j) (hjk : j < k)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    removable (logVertex i x) (logVertex j y) (logVertex k z) ↔ y^(k-i) ≤ x^(k-j)*z^(j-i) := by
  have hSplit : j-i+(k-j) = k-i := by omega
  have hLog := orientation_power_iff x y z hx hy hz (j-i) (k-j)
  rw [hSplit,Nat.cast_sub (by omega : i ≤ k),Nat.cast_sub hij.le,Nat.cast_sub hjk.le] at hLog
  simp only [removable,logVertex,Prod.fst,Prod.snd,hij,hjk,true_and]
  constructor
  · intro h
    apply hLog.mp
    nlinarith
  · intro h
    have hLine := hLog.mpr h
    nlinarith

theorem orientationProgram_chord (i j k : ℕ) (hij : i < j) (hjk : j < k)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hI : initial.indices 160 = i) (hJ : initial.indices 161 = j) (hK : initial.indices 162 = k)
    (hx : 0 < initial.registers 225) (hy : 0 < initial.registers 226) (hz : 0 < initial.registers 227) :
    ∃ steps final, execute orientationProgram steps initial = some final ∧ Halted orientationProgram final ∧
      (final.registers 230 = 1 ↔ removable (logVertex i (initial.registers 225))
        (logVertex j (initial.registers 226)) (logVertex k (initial.registers 227))) ∧
      final.memory = initial.memory ∧
      steps ≤ 13*(Nat.clog 2 (k-j+1)+Nat.clog 2 (j-i+1)+Nat.clog 2 (k-i+1))+43 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hPower,hProduct,hFlag,hMem,hIx,hReg,ht⟩ :=
    orientationProgram_correct i j k initial hpc hI hJ hK
  have hBool :
      (if initial.registers 225^(k-j)*initial.registers 227^(j-i) < initial.registers 226^(k-i)
        then (0 : ℝ) else 1) = 1 ↔
        initial.registers 226^(k-i) ≤ initial.registers 225^(k-j)*initial.registers 227^(j-i) := by
    by_cases h : initial.registers 225^(k-j)*initial.registers 227^(j-i) < initial.registers 226^(k-i)
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  refine ⟨t,final,hRun,hHalt,?_,hMem,ht⟩
  rw [hFlag]
  exact hBool.trans (removable_power_iff i j k hij hjk _ _ _ hx hy hz).symm

theorem orientationProgram_bounded_clock (i j k m : ℕ) (hj : j ≤ m) (hk : k ≤ m)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hI : initial.indices 160 = i) (hJ : initial.indices 161 = j) (hK : initial.indices 162 = k) :
    ∃ steps final, execute orientationProgram steps initial = some final ∧ Halted orientationProgram final ∧
      final.registers 230 =
        (if initial.registers 225^(k-j)*initial.registers 227^(j-i) < initial.registers 226^(k-i) then 0 else 1) ∧
      final.memory = initial.memory ∧ steps ≤ 39*Nat.clog 2 (m+1)+43 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hPower,hProduct,hFlag,hMem,hIx,hReg,ht⟩ :=
    orientationProgram_correct i j k initial hpc hI hJ hK
  have h1 := Nat.clog_mono_right 2 (Nat.add_le_add_right ((Nat.sub_le k j).trans hk) 1)
  have h2 := Nat.clog_mono_right 2 (Nat.add_le_add_right ((Nat.sub_le j i).trans hj) 1)
  have h3 := Nat.clog_mono_right 2 (Nat.add_le_add_right ((Nat.sub_le k i).trans hk) 1)
  exact ⟨t,final,hRun,hHalt,hFlag,hMem,by omega⟩

end NLAHullPowerOrientationMachine

end
