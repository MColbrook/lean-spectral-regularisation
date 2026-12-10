module

/- Ordinary-count root execution of the fixed recursive Toom program. -/
public import SpectralRegularisation.Implementation.ToomRootInputsWork

@[expose] public section

noncomputable section
namespace NLAToomRootExecution
open DeterministicSpectralRegularisation NLAToomRootProgram NLAToomRootSetup NLAToomRootInputs
open NLAFixedArityToom NLAToomDFSLevel NLAPolynomialDegree

def scratchWords (k count : ℕ) : ℕ := 67*k*count

def rootClock (k count : ℕ) : ℕ :=
  subtreeClock k (Nat.clog k count)+38*paddedCount k count+3*Nat.clog k count+24*count+110

theorem root_execution (k count a b out : ℕ) (hk : 2 ≤ k) (hCount : 0 < count)
    (p q : Polynomial ℂ) (hp : p.degree < (count : WithBot ℕ))
    (hq : q.degree < (count : WithBot ℕ))
    (hSeparateA : a+2*count ≤ out ∨ out+4*count+scratchWords k count ≤ a)
    (hSeparateB : b+2*count ≤ out ∨ out+4*count+scratchWords k count ≤ b)
    (s : MachineState) (hpc : s.pc = 0) (h0 : s.indices 0 = count)
    (h15 : s.indices 15 = a) (h16 : s.indices 16 = b) (h17 : s.indices 17 = out)
    (h18 : s.indices 18 = out+4*count)
    (hP : ∀ i < count, readComplex s.memory a i = p.coeff i)
    (hQ : ∀ i < count, readComplex s.memory b i = q.coeff i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧
      Halted (rootProgram k) final ∧ final.pc = (rootProgram k).length-1 ∧
      (∀ i < 2*count-1, readComplex final.memory out i = (p*q).coeff i) ∧
      (∀ x, x < out ∨ out+4*count+scratchWords k count ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) ∧ steps ≤ rootClock k count := by
  let N := paddedCount k count
  let level := Nat.clog k count
  let arena := out+4*count
  have hCountN : count ≤ N := count_le_paddedCount k count hk
  have hNUpper : N < k*count := by
    simpa only [Nat.max_eq_right (by omega : 1 ≤ count)] using paddedCount_lt_radix_mul k count hk
  have hNWorkspace : 67*N ≤ scratchWords k count := by dsimp [scratchWords];nlinarith only [hNUpper]
  have hPrefixSep (source : ℕ) (h : source+2*count ≤ out ∨ out+4*count+scratchWords k count ≤ source) :
      source+2*count ≤ arena ∨ arena+4*N ≤ source := by
    rcases h with h|h
    · exact Or.inl (by dsimp [arena];omega)
    · exact Or.inr (by dsimp [arena];omega)
  obtain ⟨tInputs,inputs,heInputs,hpcInputs,hNInputs,hCache,hBase,hStack,hDepth,hPInputs,hQInputs,
      hMemInputs,hIdxInputs,hRealInputs,htInputs⟩ :=
    inputs_execution k count a b out arena hk hCount p q hp hq
      (hPrefixSep a hSeparateA) (hPrefixSep b hSeparateB) s hpc h0 h15 h16 h17 h18 hP hQ
  have hpN : p.degree < ((k^level : ℕ) : WithBot ℕ) := hp.trans_le (by exact_mod_cast hCountN)
  have hqN : q.degree < ((k^level : ℕ) : WithBot ℕ) := hq.trans_le (by exact_mod_cast hCountN)
  obtain ⟨tController,controlled,heController,hpcController,hNController,hProduct,hMemController,
      hIdxController,hRealController,htController⟩ :=
    NLAToomRootController.controller_execution k level arena hk p q hpN hqN inputs hpcInputs
      hNInputs hBase hStack hDepth hPInputs hQInputs
  change controlled.indices 64 = N at hNController
  change ∀ i < 2*N-1, NLAToomStridedGather.complexWord controlled.memory (arena+4*N) i = (p*q).coeff i at hProduct
  change ∀ x, x < arena ∨ arena+67*N ≤ x → controlled.memory x = inputs.memory x at hMemController
  change tController ≤ subtreeClock k (Nat.clog k count)+2 at htController
  have hCacheController := hCache.transfer count a b out arena inputs controlled hIdxController
  let cropped := prepared k 8 9 cropAssignments controlled
  have heCrop : execute (rootProgram k) 11 controlled = some cropped :=
    setup_execution k 8 9 cropAssignments (by decide) rfl controlled hpcController
  have hCropValues : cropped.indices 0 = 2*(2*count-1) ∧
      cropped.indices 15 = arena+4*N ∧ cropped.indices 16 = out := by
    dsimp only [cropped,prepared,callResult,NLAToomDFSController.jumpState,relocateState]
    obtain ⟨hc,hs,hd⟩ := crop_values {controlled with pc := 0}
    refine ⟨?_,?_,hd.trans hCacheController.output⟩
    · rw [hc,hCacheController.count]
    · rw [hs,hCacheController.arena,hNController]
  obtain ⟨tCopy,final,heCopy,hpcFinal,hWords,hMemCopy,hIdxCopy,hRealCopy,htCopy⟩ :=
    NLAToomRootCalls.copy_execution k (2*(2*count-1)) (arena+4*N) out cropped rfl
      hCropValues.1 hCropValues.2.1 hCropValues.2.2 (Or.inl (by dsimp [arena];omega))
  have hTrace : execute (rootProgram k) (tInputs+tController+11+tCopy) s = some final := by
    rw [execute_add,execute_add,execute_add,heInputs,Option.bind_some,heController,
      Option.bind_some,heCrop,Option.bind_some,heCopy]
  refine ⟨_,final,hTrace,root_halted k final hpcFinal,?_,?_,?_,?_,?_,?_⟩
  · have hLast := last_address k
    omega
  · intro i hi
    have hc := NLAToomDFSInvariant.complexWord_of_word_copy cropped.memory final.memory
      (arena+4*N) out (2*count-1) hWords i hi
    change readComplex final.memory out i = readComplex cropped.memory (arena+4*N) i at hc
    rw [hc,show cropped.memory = controlled.memory from setup_memory k 8 9 cropAssignments controlled]
    exact hProduct i (by omega)
  · intro x hx
    rw [hMemCopy x (by dsimp [arena] at *;omega)]
    change (prepared k 8 9 cropAssignments controlled).memory x = s.memory x
    rw [setup_memory,hMemController x (by dsimp [arena] at *;omega),hMemInputs x (by dsimp [arena] at *;omega)]
  · intro r hr
    rw [hIdxCopy r (by omega),setup_cache_frame k 8 9 cropAssignments controlled
      (Or.inr (Or.inr (Or.inr rfl))) r (by omega),hIdxController r (by omega),hIdxInputs r hr]
  · intro r hr
    rw [hRealCopy r (by omega)]
    change (prepared k 8 9 cropAssignments controlled).registers r = s.registers r
    rw [setup_registers,hRealController r hr,hRealInputs r hr]
  · dsimp only [rootClock]
    have hCopy : tCopy ≤ 24*count+7 := by omega
    omega

end NLAToomRootExecution
