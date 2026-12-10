module

public import SpectralRegularisation.Implementation.ExternalUniformInverseBackendWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseRecovery
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement NLAMatrixPaddingMemory

/-! Actual source recovery from ordinary Y/W₀ arrays. This dense backend is
also usable at structured-recursion leaves. The width-dependent structured
multiplication/inversion cost of Proposition 5.4 is a separate obligation. -/

def freshBase (n a b out : ℕ) : ℕ := NLAMatrixRootSetup.rawEnd n a b out

def inputArguments : List Assignment := [
  .literal 1110 0,.add 1004 1400 1110,.add 1005 1401 1110,
  .add 1006 1402 1110,.add 1007 1403 1110]

def inverseArguments : List Assignment := [
  .literal 1110 0,.add 1404 1023 1110,.add 1300 1400 1110,
  .add 1301 1401 1110,.add 1302 1404 1110]

def productArguments : List Assignment := [
  .literal 1110 0,.add 1004 1400 1110,.add 1005 1404 1110,
  .add 1006 1402 1110,.add 1007 1403 1110]

def setupSources (q R : ℕ) : List Program := [program inputArguments]++
  NLAMatrixRootSetup.setupSources q R++[program inverseArguments]

def recoverySources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  setupSources q R++[NLAUniformGramInverseRootProgram.rootProgram scheme,
    program productArguments,NLAUniformMatrixRoot.rootProgram scheme]

def recoveryProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (recoverySources scheme) 0 (programSize (recoverySources scheme))++[.halt]

def recoveryClock (q R n : ℕ) : ℕ :=
  NLAUniformGramInverseRoot.rootClock q R n+NLAUniformMatrixRoot.rootClock q R n+47

def workspaceEnd (q R n a b out : ℕ) : ℕ := max
  (NLAUniformGramInverseRoot.workspaceEnd q R n a (freshBase n a b out))
  (NLAUniformMatrixRoot.workspaceEnd q R n (freshBase n a b out) b out)

theorem setup_trace (q R n a b out : ℕ) (s : MachineState)
    (hN : s.indices 1400 = n) (hA : s.indices 1401 = a)
    (hB : s.indices 1402 = b) (hOut : s.indices 1403 = out) :
    ∃ ticks final, ChainExecution (setupSources q R) s ticks final ∧ ticks ≤ 39 ∧
      final.indices 1300 = n ∧ final.indices 1301 = a ∧
      final.indices 1302 = freshBase n a b out ∧ final.indices 1404 = freshBase n a b out ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 1400 ≤ i → i ≠ 1404 → final.indices i = s.indices i) := by
  let args := run inputArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct inputArguments {s with pc := 0} rfl
  have hValues : args.indices 1004 = n ∧ args.indices 1005 = a ∧
      args.indices 1006 = b ∧ args.indices 1007 = out := by
    simp [args,inputArguments,run,applyAssignment,value,destination,hN,hA,hB,hOut]
  have argIndex (i : ℕ) (hi : 1400 ≤ i) : args.indices i = s.indices i := by
    apply run_index_outside
    simp [inputArguments,destination]
    omega
  obtain ⟨t,allocated,hAllocated,ht,hNode,hm,hr,hn,ha,hb,ho,hLevel,hi⟩ :=
    NLAMatrixRootSetup.setupSources_trace q R n (args.indices 64) a b out args
      hValues.1 hValues.2.1 hValues.2.2.1 hValues.2.2.2 rfl
  have allocIndex (i : ℕ) (hi' : 1400 ≤ i) : allocated.indices i = s.indices i :=
    (hi i (by omega)).trans (argIndex i hi')
  let final := run inverseArguments {allocated with pc := 0}
  obtain ⟨heFinal,hhFinal,hpFinal⟩ := program_correct inverseArguments {allocated with pc := 0} rfl
  have hFinalValues : final.indices 1300 = n ∧ final.indices 1301 = a ∧
      final.indices 1302 = freshBase n a b out ∧ final.indices 1404 = freshBase n a b out := by
    simp [final,inverseArguments,run,applyAssignment,value,destination,
      allocIndex 1400 (by decide),allocIndex 1401 (by decide),hN,hA,
      hNode.coefficientBase,freshBase]
  have hHead := ChainExecution.cons (program inputArguments) _ s args allocated 5 t heArgs hhArgs hAllocated
  have hLast := ChainExecution.cons (program inverseArguments) [] allocated final final 5 0 heFinal hhFinal (ChainExecution.nil final)
  have hAll := NLAMatrixLinearForms.chainExecution_append hHead hLast
  refine ⟨(5+1+t)+(5+1+0),final,?_,by omega,hFinalValues.1,hFinalValues.2.1,
    hFinalValues.2.2.1,hFinalValues.2.2.2,?_,?_,?_⟩
  · simpa only [setupSources,List.cons_append,List.nil_append] using hAll
  · change (run inverseArguments {allocated with pc := 0}).memory = s.memory
    rw [run_memory,hm]
    exact run_memory _ _
  · change (run inverseArguments {allocated with pc := 0}).registers = s.registers
    rw [run_reals,hr]
    exact run_reals _ _
  · intro i hi' hApart
    have hLastIndex : final.indices i = allocated.indices i := by
      apply run_index_outside
      simp [inverseArguments,destination]
      omega
    exact hLastIndex.trans (allocIndex i hi')

/-- Both inverse identities are certified for the actually computed Y inverse;
the recovered array is its actual matrix product with the original W₀. -/
theorem recovery_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n a b out : ℕ) (s : MachineState)
    (hN : s.indices 1400 = n) (hA : s.indices 1401 = a)
    (hB : s.indices 1402 = b) (hOut : s.indices 1403 = out)
    (hUnit : IsUnit (readMatrix s.memory a n)) :
    ∃ (ticks : ℕ) (final : MachineState) (K : Matrix (Fin n) (Fin n) ℂ),
      ChainExecution (recoverySources scheme) s ticks final ∧ ticks ≤ recoveryClock q R n ∧
      K*readMatrix s.memory a n = 1 ∧ readMatrix s.memory a n*K = 1 ∧
      readMatrix final.memory out n = K*readMatrix s.memory b n ∧
      (∀ x, (x < out ∨ out+2*n*n ≤ x) →
        (x < freshBase n a b out ∨ workspaceEnd q R n a b out ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1405 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let base := freshBase n a b out
  have hEnds := NLAMatrixRootSetup.rawEnd_covers n a b out
  change a+2*n*n ≤ base ∧ b+2*n*n ≤ base ∧ out+2*n*n ≤ base at hEnds
  obtain ⟨tSetup,ready,hSetup,htSetup,hn,ha,ho,hBase,hmReady,hrReady,hiReady⟩ :=
    setup_trace q R n a b out s hN hA hB hOut
  have hUnitReady : IsUnit (readMatrix ready.memory a n) := by rwa [hmReady]
  obtain ⟨tInv,inverted,heInv,hhInv,hpInv,htInv,hLeft,hRight,hmInv,hiInv,hrInv⟩ :=
    NLAUniformGramInverseRoot.rootProgram_correct scheme hq n a base {ready with pc := 0} rfl hn ha ho hUnitReady
  rw [hmReady] at hLeft hRight
  have hInvFresh : base ≤ NLAUniformGramInverseRootSetup.freshBase n a base := by
    unfold NLAUniformGramInverseRootSetup.freshBase
    omega
  have hLow (x : ℕ) (hx : x < base) : inverted.memory x = s.memory x :=
    (hmInv x (Or.inl hx) (Or.inl (by omega))).trans (congrFun hmReady x)
  have hW₀ := readMatrix_low_frame s.memory inverted.memory b n base hEnds.2.1 hLow
  let args := run productArguments {inverted with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct productArguments {inverted with pc := 0} rfl
  have high (i : ℕ) (hi : 1400 ≤ i) (hApart : i ≠ 1404) : inverted.indices i = s.indices i :=
    (hiInv i (by omega)).trans (hiReady i hi hApart)
  have hInvBase : inverted.indices 1404 = base := (hiInv 1404 (by decide)).trans hBase
  have hValues : args.indices 1004 = n ∧ args.indices 1005 = base ∧
      args.indices 1006 = b ∧ args.indices 1007 = out := by
    simp [args,productArguments,run,applyAssignment,value,destination,hInvBase,
      high 1400 (by decide) (by decide),high 1402 (by decide) (by decide),
      high 1403 (by decide) (by decide),hN,hB,hOut]
  have hmArgs : args.memory = inverted.memory := run_memory _ _
  have hrArgs : args.registers = inverted.registers := run_reals _ _
  have hiArgs (i : ℕ) (hi : 1405 ≤ i) : args.indices i = inverted.indices i := by
    apply run_index_outside
    simp [productArguments,destination]
    omega
  obtain ⟨tMul,final,heMul,hhMul,hpMul,htMul,hValue,hmMul,hiMul,hrMul⟩ :=
    NLAUniformMatrixRoot.rootProgram_correct scheme hq n base b out {args with pc := 0}
      rfl hValues.1 hValues.2.1 hValues.2.2.1 hValues.2.2.2
  rw [hmArgs,hW₀] at hValue
  have hTail := ChainExecution.cons (NLAUniformMatrixRoot.rootProgram scheme) [] args final final tMul 0 heMul hhMul (ChainExecution.nil final)
  have hArgsTail := ChainExecution.cons (program productArguments) _ inverted args final 5 _ heArgs hhArgs hTail
  have hInvTail := ChainExecution.cons (NLAUniformGramInverseRootProgram.rootProgram scheme) _ ready inverted final tInv _ heInv hhInv hArgsTail
  have hAll := NLAMatrixLinearForms.chainExecution_append hSetup hInvTail
  refine ⟨tSetup+(tInv+1+(5+1+(tMul+1+0))),final,readMatrix inverted.memory base n,
    ?_,?_,hLeft,hRight,hValue,?_,?_,?_⟩
  · simpa only [recoverySources] using hAll
  · change _ ≤ NLAUniformGramInverseRoot.rootClock q R n+NLAUniformMatrixRoot.rootClock q R n+47
    change tMul ≤ NLAUniformMatrixRoot.rootClock q R n at htMul
    omega
  · intro x hOutApart hx
    change x < base ∨ max (NLAUniformGramInverseRoot.workspaceEnd q R n a base)
      (NLAUniformMatrixRoot.workspaceEnd q R n base b out) ≤ x at hx
    have hInvOutApart : x < base ∨ base+2*n*n ≤ x := by
      have hCover := NLAMatrixRootSetup.rawEnd_covers n base b out
      unfold NLAUniformMatrixRoot.workspaceEnd at hx
      omega
    have hInvWorkApart : x < NLAUniformGramInverseRootSetup.freshBase n a base ∨
        NLAUniformGramInverseRoot.workspaceEnd q R n a base ≤ x := by
      omega
    have hMulWorkApart : x < NLAMatrixRootSetup.rawEnd n base b out ∨
        NLAUniformMatrixRoot.workspaceEnd q R n base b out ≤ x := by
      have hCover := NLAMatrixRootSetup.rawEnd_covers n base b out
      omega
    exact (hmMul x hOutApart hMulWorkApart).trans ((congrFun hmArgs x).trans
      ((hmInv x hInvOutApart hInvWorkApart).trans (congrFun hmReady x)))
  · intro i hi
    exact (hiMul i (by omega)).trans ((hiArgs i hi).trans ((hiInv i (by omega)).trans
      (hiReady i (by omega) (by omega))))
  · intro i hi
    exact (hrMul i hi).trans ((congrFun hrArgs i).trans ((hrInv i hi).trans (congrFun hrReady i)))

theorem recoveryProgram_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n a b out : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 1400 = n) (hA : s.indices 1401 = a)
    (hB : s.indices 1402 = b) (hOut : s.indices 1403 = out)
    (hUnit : IsUnit (readMatrix s.memory a n)) :
    ∃ (ticks : ℕ) (final : MachineState) (K : Matrix (Fin n) (Fin n) ℂ),
      execute (recoveryProgram scheme) ticks s = some final ∧ Halted (recoveryProgram scheme) final ∧
      final.pc = programSize (recoverySources scheme) ∧ ticks ≤ recoveryClock q R n ∧
      K*readMatrix s.memory a n = 1 ∧ readMatrix s.memory a n*K = 1 ∧
      readMatrix final.memory out n = K*readMatrix s.memory b n ∧
      (∀ x, (x < out ∨ out+2*n*n ≤ x) →
        (x < freshBase n a b out ∨ workspaceEnd q R n a b out ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1405 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,result,K,hTrace,ht,hLeft,hRight,hValue,hm,hi,hr⟩ :=
    recovery_trace scheme hq n a b out s hN hA hB hOut hUnit
  have hNonempty : recoverySources scheme ≠ [] := by simp [recoverySources,setupSources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize (recoverySources scheme))
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc := 0} = s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc := programSize (recoverySources scheme)}
  refine ⟨ticks,final,K,he,?_,rfl,ht,hLeft,hRight,hValue,hm,hi,hr⟩
  change (recoveryProgram scheme)[programSize (recoverySources scheme)]? = some .halt
  rw [recoveryProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem recoveryProgram_in_caller {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (before after : Program) (stop : Instruction) (n a b out : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hN : s.indices 1400 = n) (hA : s.indices 1401 = a)
    (hB : s.indices 1402 = b) (hOut : s.indices 1403 = out)
    (hUnit : IsUnit (readMatrix s.memory a n)) :
    ∃ (ticks : ℕ) (final : MachineState) (K : Matrix (Fin n) (Fin n) ℂ),
      execute (embedProgram before (recoveryProgram scheme) after stop) ticks s = some final ∧
      (embedProgram before (recoveryProgram scheme) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+programSize (recoverySources scheme) ∧ ticks ≤ recoveryClock q R n ∧
      K*readMatrix s.memory a n = 1 ∧ readMatrix s.memory a n*K = 1 ∧
      readMatrix final.memory out n = K*readMatrix s.memory b n ∧
      (∀ x, (x < out ∨ out+2*n*n ≤ x) →
        (x < freshBase n a b out ∨ workspaceEnd q R n a b out ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1405 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,K,he,hh,hp,ht,hLeft,hRight,hValue,hm,hi,hr⟩ :=
    recoveryProgram_correct scheme hq n a b out source rfl hN hA hB hOut hUnit
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before (recoveryProgram scheme) after stop ticks source result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,K,heCaller,
    embedProgram_halt_target before (recoveryProgram scheme) after stop result hh,
    congrArg (before.length+·) hp,ht,hLeft,hRight,hValue,hm,hi,hr⟩

theorem original_inverse_identities {n : ℕ} (X₀ W₀ Y K : Matrix (Fin n) (Fin n) ℂ)
    (hW₀X₀ : W₀*X₀ = 1) (hX₀W₀ : X₀*W₀ = 1) (hKY : K*Y = 1) (hYK : Y*K = 1) :
    (K*W₀)*(X₀*Y) = 1 ∧ (X₀*Y)*(K*W₀) = 1 := by
  constructor
  · calc
      (K*W₀)*(X₀*Y) = (K*(W₀*X₀))*Y := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW₀X₀,Matrix.mul_one,hKY]
  · calc
      (X₀*Y)*(K*W₀) = (X₀*(Y*K))*W₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hYK,Matrix.mul_one,hX₀W₀]

/-- The returned inverse for the original coordinate basis is the actually
stored product. X₀ is only its mathematical interpretation; it is not a second
inverse oracle or a runtime table needed by this recovery routine. -/
theorem original_basis_recovery_correct {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n a b out : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 1400 = n) (hA : s.indices 1401 = a)
    (hB : s.indices 1402 = b) (hOut : s.indices 1403 = out)
    (hUnit : IsUnit (readMatrix s.memory a n)) (X₀ : Matrix (Fin n) (Fin n) ℂ)
    (hW₀X₀ : readMatrix s.memory b n*X₀ = 1) (hX₀W₀ : X₀*readMatrix s.memory b n = 1) :
    ∃ ticks final, execute (recoveryProgram scheme) ticks s = some final ∧ Halted (recoveryProgram scheme) final ∧
      final.pc = programSize (recoverySources scheme) ∧ ticks ≤ recoveryClock q R n ∧
      readMatrix final.memory out n*(X₀*readMatrix s.memory a n) = 1 ∧
      (X₀*readMatrix s.memory a n)*readMatrix final.memory out n = 1 ∧
      (∀ x, (x < out ∨ out+2*n*n ≤ x) →
        (x < freshBase n a b out ∨ workspaceEnd q R n a b out ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1405 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,final,K,he,hh,hp,ht,hLeft,hRight,hValue,hm,hi,hr⟩ :=
    recoveryProgram_correct scheme hq n a b out s hpc hN hA hB hOut hUnit
  have h := original_inverse_identities X₀ (readMatrix s.memory b n) (readMatrix s.memory a n) K
    hW₀X₀ hX₀W₀ hLeft hRight
  rw [←hValue] at h
  exact ⟨ticks,final,he,hh,hp,ht,h.1,h.2,hm,hi,hr⟩

theorem recoveryClock_strict_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ n,
      (recoveryClock q R n:ℝ) ≤ C*((max 1 n:ℕ):ℝ)^ω := by
  obtain ⟨ω₁,hTwo₁,hω₁,C₁,hC₁,hInv⟩ :=
    NLAUniformGramInverseRuntime.rootClock_strict_exponent q R p hq hRank hGap
  obtain ⟨ω₂,hTwo₂,hω₂,C₂,hC₂,hMul⟩ :=
    NLAFastGramInverseRuntime.exists_matrix_clock_exponent q R p hq hRank hGap
  let ω := max ω₁ ω₂
  have hTwo : 2 < ω := lt_of_lt_of_le hTwo₁ (le_max_left _ _)
  refine ⟨ω,hTwo,max_lt hω₁ hω₂,C₁+C₂+47,by positivity,?_⟩
  intro n
  have hBase : (1:ℝ) ≤ ((max 1 n:ℕ):ℝ) := by exact_mod_cast (le_max_left 1 n)
  have hPower₁ := Real.rpow_le_rpow_of_exponent_le hBase (le_max_left ω₁ ω₂)
  have hPower₂ := Real.rpow_le_rpow_of_exponent_le hBase (le_max_right ω₁ ω₂)
  have hOne := Real.one_le_rpow hBase (by linarith : 0 ≤ ω)
  have hInvBound := (hInv n).trans (mul_le_mul_of_nonneg_left hPower₁ hC₁.le)
  have hMulBound := (hMul n).trans (mul_le_mul_of_nonneg_left hPower₂ hC₂.le)
  change ((NLAUniformGramInverseRoot.rootClock q R n+NLAUniformMatrixRoot.rootClock q R n+47:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hInvBound,hMulBound,hOne]

end NLAStructuredInverseRecovery
