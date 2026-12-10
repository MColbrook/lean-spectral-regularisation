module

/- Actual ordinary-input prefix: compute capacity and construct both padded
   coefficient arrays before entering the fixed recursive controller. -/
public import SpectralRegularisation.Implementation.ToomRootCallsWork

@[expose] public section

noncomputable section
namespace NLAToomRootInputs
open DeterministicSpectralRegularisation NLAToomRootProgram NLAToomRootSetup
open NLAToomRootCalls NLAPolynomialDegree NLANaturalIndexCode

structure CacheContext (count a b out arena : ℕ) (s : MachineState) : Prop where
  count : s.indices 1004 = count
  left : s.indices 1005 = a
  right : s.indices 1006 = b
  output : s.indices 1007 = out
  arena : s.indices 1008 = arena

theorem CacheContext.transfer (count a b out arena : ℕ) (s t : MachineState)
    (h : CacheContext count a b out arena s)
    (hi : ∀ r, 1004 ≤ r → t.indices r = s.indices r) :
    CacheContext count a b out arena t := by
  exact ⟨(hi 1004 (by decide)).trans h.count,(hi 1005 (by decide)).trans h.left,
    (hi 1006 (by decide)).trans h.right,(hi 1007 (by decide)).trans h.output,
    (hi 1008 (by decide)).trans h.arena⟩

theorem setup_pc (k b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared k b next assignments s).pc = address k next := rfl

theorem setup_cache_frame (k b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (hWhich : assignments = leftPadAssignments ∨ assignments = rightPadAssignments ∨
      assignments = controllerAssignments ∨ assignments = cropAssignments) :
    ∀ r, 1004 ≤ r → (prepared k b next assignments s).indices r = s.indices r := by
  intro r hr
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact other_setup_frame assignments {s with pc := 0} r hr hWhich

theorem setup_size_frame (k b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (hWhich : assignments = leftPadAssignments ∨ assignments = rightPadAssignments ∨
      assignments = controllerAssignments ∨ assignments = cropAssignments) :
    (prepared k b next assignments s).indices 64 = s.indices 64 := by
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl <;>
    simp [leftPadAssignments,rightPadAssignments,controllerAssignments,cropAssignments,destination]

theorem complexWord_of_interval_frame (old new : ℕ → ℝ) (base start count length : ℕ)
    (hFrame : ∀ x, x < start ∨ start+length ≤ x → new x = old x)
    (hSeparate : base+2*count ≤ start ∨ start+length ≤ base) :
    ∀ i < count, readComplex new base i = readComplex old base i := by
  intro i hi
  apply Complex.ext
  · apply hFrame; rcases hSeparate with h|h <;> omega
  · apply hFrame; rcases hSeparate with h|h <;> omega

theorem inputs_execution (k count a b out arena : ℕ) (hk : 2 ≤ k) (hCount : 0 < count)
    (p q : Polynomial ℂ) (hp : p.degree < (count : WithBot ℕ))
    (hq : q.degree < (count : WithBot ℕ))
    (hSeparateA : a+2*count ≤ arena ∨ arena+4*NLAFixedArityToom.paddedCount k count ≤ a)
    (hSeparateB : b+2*count ≤ arena ∨ arena+4*NLAFixedArityToom.paddedCount k count ≤ b)
    (s : MachineState) (hpc : s.pc = 0) (h0 : s.indices 0 = count)
    (h15 : s.indices 15 = a) (h16 : s.indices 16 = b) (h17 : s.indices 17 = out)
    (h18 : s.indices 18 = arena)
    (hP : ∀ i < count, readComplex s.memory a i = p.coeff i)
    (hQ : ∀ i < count, readComplex s.memory b i = q.coeff i) :
    ∃ steps final, execute (rootProgram k) steps s = some final ∧ final.pc = address k 7 ∧
      final.indices 64 = NLAFixedArityToom.paddedCount k count ∧
      CacheContext count a b out arena final ∧
      final.indices 1001 = arena ∧
      final.indices 1000 = arena+64*NLAFixedArityToom.paddedCount k count ∧
      final.indices 1002 = 0 ∧
      (∀ i < NLAFixedArityToom.paddedCount k count, readComplex final.memory arena i = p.coeff i) ∧
      (∀ i < NLAFixedArityToom.paddedCount k count,
        readComplex final.memory (arena+2*NLAFixedArityToom.paddedCount k count) i = q.coeff i) ∧
      (∀ x, x < arena ∨ arena+4*NLAFixedArityToom.paddedCount k count ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ 38*NLAFixedArityToom.paddedCount k count+3*Nat.clog k count+90 := by
  let N := NLAFixedArityToom.paddedCount k count
  let cached := prepared k 0 1 cacheAssignments s
  have hCacheRun : execute (rootProgram k) 7 s = some cached := by
    exact setup_execution k 0 1 cacheAssignments (by decide) rfl s (by simpa [address] using hpc)
  have hCache : CacheContext count a b out arena cached := by
    dsimp only [CacheContext,cached,prepared,callResult,NLAToomDFSController.jumpState,relocateState]
    obtain ⟨hc,ha,hb,ho,he⟩ := cache_values s
    exact ⟨hc.trans h0,ha.trans h15,hb.trans h16,ho.trans h17,he.trans h18⟩
  obtain ⟨capacity,hCapRun,hCapPc,hN,hLevel,hCountLe,hUpper,hCapMem,hCapReal,hCapIdx⟩ :=
    capacity_execution k count hk cached rfl hCache.count
  have hCountN : count ≤ N := by simpa only [hN] using hCountLe
  have hCapCache := hCache.transfer count a b out arena cached capacity (by
    intro r hr; apply hCapIdx; simp; omega)
  let left := prepared k 2 3 leftPadAssignments capacity
  have hLeftRun : execute (rootProgram k) 6 capacity = some left :=
    setup_execution k 2 3 leftPadAssignments (by decide) rfl capacity hCapPc
  have hLeftCache := hCapCache.transfer count a b out arena capacity left
    (setup_cache_frame k 2 3 leftPadAssignments capacity (Or.inl rfl))
  have hLeftValues : left.indices 0 = N ∧ left.indices 1 = count ∧
      left.indices 16 = a ∧ left.indices 17 = arena := by
    dsimp only [left,prepared,callResult,NLAToomDFSController.jumpState,relocateState]
    obtain ⟨h0,h1,h16,h17⟩ := leftPad_values capacity
    exact ⟨h0.trans hN,h1.trans hCapCache.count,h16.trans hCapCache.left,h17.trans hCapCache.arena⟩
  have hWordsLeft : ∀ i < count, readComplex left.memory a i = p.coeff i := by
    intro i hi
    dsimp only [left]
    rw [setup_memory,hCapMem,show cached.memory = s.memory from setup_memory k 0 1 cacheAssignments s]
    exact hP i hi
  obtain ⟨tLeft,paddedLeft,hPadLeftRun,hPadLeftPc,hPadLeft,hPadLeftMem,hPadLeftIdx,hPadLeftReal,hPadLeftCost⟩ :=
    pad_execution k 3 4 N count a arena (by decide) rfl p hp hCountN
      (by rcases hSeparateA with h|h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl (by omega)))
      left rfl hLeftValues.1 hLeftValues.2.1 hLeftValues.2.2.1 hLeftValues.2.2.2 hWordsLeft
  have hPadLeftCache := hLeftCache.transfer count a b out arena left paddedLeft (by
    intro r hr; exact hPadLeftIdx r (by omega))
  have hPadLeftN : paddedLeft.indices 64 = N :=
    (hPadLeftIdx 64 (by decide)).trans ((setup_size_frame k 2 3 leftPadAssignments capacity (Or.inl rfl)).trans hN)
  let right := prepared k 4 5 rightPadAssignments paddedLeft
  have hRightRun : execute (rootProgram k) 8 paddedLeft = some right :=
    setup_execution k 4 5 rightPadAssignments (by decide) rfl paddedLeft hPadLeftPc
  have hRightCache := hPadLeftCache.transfer count a b out arena paddedLeft right
    (setup_cache_frame k 4 5 rightPadAssignments paddedLeft (Or.inr (Or.inl rfl)))
  have hRightValues : right.indices 0 = N ∧ right.indices 1 = count ∧
      right.indices 16 = b ∧ right.indices 17 = arena+2*N := by
    dsimp only [right,prepared,callResult,NLAToomDFSController.jumpState,relocateState]
    obtain ⟨h0,h1,h16,h17⟩ := rightPad_values {paddedLeft with pc := 0}
    exact ⟨h0.trans hPadLeftN,h1.trans hPadLeftCache.count,h16.trans hPadLeftCache.right,
      by rw [h17,hPadLeftCache.arena,hPadLeftN]⟩
  have hWordsRight : ∀ i < count, readComplex right.memory b i = q.coeff i := by
    intro i hi
    dsimp only [right]
    rw [setup_memory,complexWord_of_interval_frame left.memory paddedLeft.memory b arena count (2*N)
      hPadLeftMem (by rcases hSeparateB with h|h; exact Or.inl h; exact Or.inr (by omega)) i hi]
    dsimp only [left]
    rw [setup_memory,hCapMem,show cached.memory = s.memory from setup_memory k 0 1 cacheAssignments s]
    exact hQ i hi
  obtain ⟨tRight,paddedRight,hPadRightRun,hPadRightPc,hPadRight,hPadRightMem,hPadRightIdx,hPadRightReal,hPadRightCost⟩ :=
    pad_execution k 5 6 N count b (arena+2*N) (by decide) rfl q hq hCountN
      (by rcases hSeparateB with h|h; exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inl (by omega)))
      right rfl hRightValues.1 hRightValues.2.1 hRightValues.2.2.1 hRightValues.2.2.2 hWordsRight
  have hPadRightCache := hRightCache.transfer count a b out arena right paddedRight (by
    intro r hr; exact hPadRightIdx r (by omega))
  have hPadRightN : paddedRight.indices 64 = N :=
    (hPadRightIdx 64 (by decide)).trans
      ((setup_size_frame k 4 5 rightPadAssignments paddedLeft (Or.inr (Or.inl rfl))).trans hPadLeftN)
  let final := prepared k 6 7 controllerAssignments paddedRight
  have hFinalRun : execute (rootProgram k) 7 paddedRight = some final :=
    setup_execution k 6 7 controllerAssignments (by decide) rfl paddedRight hPadRightPc
  have hFinalValues : final.indices 1001 = arena ∧ final.indices 1000 = arena+64*N ∧ final.indices 1002 = 0 := by
    dsimp only [final,prepared,callResult,NLAToomDFSController.jumpState,relocateState]
    obtain ⟨hb,hs,hd⟩ := controller_values {paddedRight with pc := 0}
    exact ⟨hb.trans hPadRightCache.arena,by rw [hs,hPadRightCache.arena,hPadRightN],hd⟩
  have hFinalTrace : execute (rootProgram k) (7+(3*Nat.clog k count+5+1)+6+tLeft+8+tRight+7) s = some final := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,
      hCacheRun,Option.bind_some,hCapRun,Option.bind_some,hLeftRun,Option.bind_some,
      hPadLeftRun,Option.bind_some,hRightRun,Option.bind_some,hPadRightRun,Option.bind_some]
    exact hFinalRun
  refine ⟨_,final,hFinalTrace,rfl,?_,?_,hFinalValues.1,hFinalValues.2.1,hFinalValues.2.2,?_,?_,?_,?_,?_,by omega⟩
  · exact (setup_size_frame k 6 7 controllerAssignments paddedRight (Or.inr (Or.inr (Or.inl rfl)))).trans hPadRightN
  · exact hPadRightCache.transfer count a b out arena paddedRight final
      (setup_cache_frame k 6 7 controllerAssignments paddedRight (Or.inr (Or.inr (Or.inl rfl))))
  · intro i hi
    dsimp only [final]
    rw [setup_memory,complexWord_of_interval_frame right.memory paddedRight.memory arena (arena+2*N) N (2*N)
      hPadRightMem (Or.inl (by omega)) i hi]
    dsimp only [right]
    rw [setup_memory]
    exact hPadLeft i hi
  · intro i hi
    dsimp only [final]
    rw [setup_memory]
    exact hPadRight i hi
  · intro x hx
    dsimp only [final]
    rw [setup_memory,hPadRightMem x (by omega)]
    dsimp only [right]
    rw [setup_memory,hPadLeftMem x (by omega)]
    dsimp only [left]
    rw [setup_memory,hCapMem,show cached.memory = s.memory from setup_memory k 0 1 cacheAssignments s]
  · intro r hr
    have hCacheIdx : cached.indices r = s.indices r := by
      dsimp only [cached,prepared,callResult,NLAToomDFSController.jumpState,relocateState]
      exact cache_frame s r (by omega)
    rw [setup_cache_frame k 6 7 controllerAssignments paddedRight (Or.inr (Or.inr (Or.inl rfl))) r (by omega),
      hPadRightIdx r (by omega),setup_cache_frame k 4 5 rightPadAssignments paddedLeft (Or.inr (Or.inl rfl)) r (by omega),
      hPadLeftIdx r (by omega),setup_cache_frame k 2 3 leftPadAssignments capacity (Or.inl rfl) r (by omega),
      hCapIdx r (by simp;omega),hCacheIdx]
  · intro r hr
    change (prepared k 6 7 controllerAssignments paddedRight).registers r = s.registers r
    rw [setup_registers,hPadRightReal r (by omega)]
    dsimp only [right]
    rw [setup_registers,hPadLeftReal r (by omega)]
    dsimp only [left]
    rw [setup_registers,hCapReal,show cached.registers = s.registers from setup_registers k 0 1 cacheAssignments s]

end NLAToomRootInputs
