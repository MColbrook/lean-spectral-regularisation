module

public import SpectralRegularisation.Implementation.NewtonRemainderMachineWork

@[expose] public section

/-! Uniform ordinary-input monic division, conditional on an actual
equal-size product program. No fast multiplication existence claim is
made by the name of this client. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAFastMonicDivisionMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLANewtonReciprocal NLANewtonDivisionAlgebra NLANewtonDivisionRefinement
  NLANewtonStepMachine NLANewtonDivisionPreparation NLATruncatedReciprocalMachine

def preparationStop : Instruction := .indexLiteral 2 0 84
def reciprocalStop (code : Program) : Instruction := .indexLiteral 2 0 (373+2*code.length)
def quotientStop (code : Program) : Instruction := .indexLiteral 2 0 (503+3*code.length)

def beforeReciprocal : Program := preparationProgram.map (relocateInstruction 0 preparationStop)
def beforeQuotient (code : Program) : Program := beforeReciprocal ++
  (reciprocalProgram code).map (relocateInstruction 84 (reciprocalStop code))
def beforeRemainder (code : Program) : Program := beforeQuotient code ++
  (NLANewtonQuotientMachine.quotientProgram code).map
    (relocateInstruction (373+2*code.length) (quotientStop code))
def divisionProgram (code : Program) : Program := embedProgram (beforeRemainder code)
  (NLANewtonRemainderMachine.remainderProgram code) [] .halt

def afterQuotient (code : Program) : Program :=
  (NLANewtonRemainderMachine.remainderProgram code).map
    (relocateInstruction (503+3*code.length) .halt)
def afterReciprocal (code : Program) : Program :=
  (NLANewtonQuotientMachine.quotientProgram code).map
    (relocateInstruction (373+2*code.length) (quotientStop code)) ++ afterQuotient code
def afterPreparation (code : Program) : Program :=
  (reciprocalProgram code).map (relocateInstruction 84 (reciprocalStop code)) ++ afterReciprocal code

theorem beforeReciprocal_length : beforeReciprocal.length = 84 := by
  simp [beforeReciprocal, preparationProgram_length]
theorem beforeQuotient_length (code : Program) : (beforeQuotient code).length = 373+2*code.length := by
  simp [beforeQuotient, beforeReciprocal_length, reciprocalProgram_length]; omega
theorem beforeRemainder_length (code : Program) : (beforeRemainder code).length = 503+3*code.length := by
  simp [beforeRemainder, beforeQuotient_length, NLANewtonQuotientMachine.quotientProgram_length]; omega
theorem divisionProgram_length (code : Program) : (divisionProgram code).length = 644+4*code.length := by
  simp [divisionProgram, embedProgram, beforeRemainder_length,
    NLANewtonRemainderMachine.remainderProgram_length]; omega

theorem program_as_preparation (code : Program) : divisionProgram code =
    embedProgram [] preparationProgram (afterPreparation code) preparationStop := by
  simp only [divisionProgram, embedProgram, beforeRemainder_length, List.length_nil]
  simp [beforeRemainder, beforeQuotient, beforeReciprocal,
    afterPreparation, afterReciprocal, afterQuotient, List.append_assoc]
theorem program_as_reciprocal (code : Program) : divisionProgram code =
    embedProgram beforeReciprocal (reciprocalProgram code) (afterReciprocal code) (reciprocalStop code) := by
  simp only [divisionProgram, embedProgram, beforeRemainder_length, beforeReciprocal_length]
  simp [beforeRemainder, beforeQuotient, afterReciprocal, afterQuotient, List.append_assoc]
theorem program_as_quotient (code : Program) : divisionProgram code =
    embedProgram (beforeQuotient code) (NLANewtonQuotientMachine.quotientProgram code)
      (afterQuotient code) (quotientStop code) := by
  simp only [divisionProgram, embedProgram, beforeRemainder_length, beforeQuotient_length]
  simp [beforeRemainder, afterQuotient, List.append_assoc]

def advanced (pc : ℕ) (s : MachineState) : MachineState :=
  {s with pc := pc, indices := Function.update s.indices 2 0}
theorem advance_execute (code : Program) (pc : ℕ) (s : MachineState)
    (hStop : (divisionProgram code)[s.pc]? = some (.indexLiteral 2 0 pc)) :
    execute (divisionProgram code) 1 s = some (advanced pc s) := by
  simp [execute, step, hStop, advanced]
theorem advanced_indices (pc : ℕ) (s : MachineState) (i : ℕ) (hi : i ≠ 2) :
    (advanced pc s).indices i = s.indices i := by
  simp [advanced, Function.update_of_ne hi]

theorem dividend_count_le_product_count (N d P : ℕ)
    (hdP : d+1 ≤ P) (hLP : N-d ≤ P) : N ≤ 2*P-1 := by omega

theorem reverse_support (g : Polynomial ℂ) : g.reverse.degree < ((g.natDegree+1 : ℕ) : WithBot ℕ) := by
  exact degree_le_natDegree.trans_lt (by
    exact_mod_cast lt_of_le_of_lt (reverse_natDegree_le g) (Nat.lt_succ_self g.natDegree))

/-- Raw ordinary-array monic division. Degree, capacities, reversals,
reciprocal, quotient and remainder are computed internally. Only the
actual multiplication-program contract remains conditional. -/
theorem divisionProgram_correct (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (N Uq psrc qsrc B : ℕ)
    (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*Uq ≤ B)
    (p g : Polynomial ℂ) (hg : g.Monic)
    (hp : p.degree < (N : WithBot ℕ)) (hDegree : g.degree < (Uq : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1041 = N) (hUq : initial.indices 1045 = Uq)
    (hPSource : initial.indices 1040 = psrc) (hQSource : initial.indices 1044 = qsrc)
    (hB : initial.indices 1047 = B)
    (hPWords : ∀ i < N, readComplex initial.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex initial.memory qsrc i = g.coeff i) :
    let M := g.natDegree+1
    let L := N-g.natDegree
    let P := workCapacity M L
    let K := Nat.clog 2 (max M L)
    let wb := B+2*M+2*N
    ∃ steps final, execute (divisionProgram code) steps initial = some final ∧
      Halted (divisionProgram code) final ∧ final.pc = 643+4*code.length ∧
      final.indices 1024 = P ∧ final.indices 1026 = wb ∧
      final.indices 1043 = g.natDegree ∧ final.indices 1046 = L ∧
      M ≤ P ∧ L ≤ P ∧ 0 < P ∧ P < 2*max 1 (max M L) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (p /ₘ g).coeff i) ∧
      (∀ i < N, readComplex final.memory (B+2*M) i = (p %ₘ g).coeff i) ∧
      (∀ addr, addr < B ∨ wb+10*P+scratchWords P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1053 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(2*clock P+48*P+102)+2*clock P+95*P+52*N+11*L+23*Uq+3*K+366 := by
  let M := g.natDegree+1
  let L := N-g.natDegree
  let P := workCapacity M L
  let K := Nat.clog 2 (max M L)
  let rp := B+2*M
  let wb := rp+2*N
  obtain ⟨t1, s1, ex1, stop1, pc1, layout1, eff1, src1, count1, request1,
      revG1, revP1, mem1, ix1, re1, cost1⟩ :=
    preparationProgram_in_caller [] (afterPreparation code) preparationStop N Uq psrc qsrc B
      hPBefore hQBefore p g hg hDegree initial (by simpa using hpc)
      hN hUq hPSource hQSource hB hPWords hQWords
  rw [← program_as_preparation code] at ex1 stop1
  have jump1 := advance_execute code 84 s1 (by simpa only [preparationStop] using stop1)
  have hWB1 : s1.indices 1026 = wb := by simpa only [wb, rp, M] using layout1.workspace
  have hGuard : g.reverse.coeff 0 ≠ 0 := by rw [monic_reverse_constant g hg]; exact one_ne_zero
  obtain ⟨t2, s2, ex2, stop2, pc2, k2, cap2, prec2, origin2, m2, l2, pos2, size2,
      f2, inv2, canonical2, mem2, ix2, re2, cost2⟩ :=
    reciprocalProgram_in_caller beforeReciprocal (afterReciprocal code) (reciprocalStop code)
      code scratchWords clock backend M L B wb (Or.inl (by dsimp [wb, rp]; omega))
      g.reverse (reverse_support g) hGuard (advanced 84 s1)
      (by simp [advanced, beforeReciprocal_length])
      (by simpa [advanced, M] using count1) (by simpa [advanced, L] using request1)
      (by simpa [advanced] using src1) hWB1 revG1
  rw [← program_as_reciprocal code] at ex2 stop2
  have hMeta2 (i : ℕ) (hi : 1037 ≤ i) : s2.indices i = s1.indices i :=
    (ix2 i hi).trans (advanced_indices 84 s1 i (by omega))
  have hL2 : s2.indices 1046 = L := (hMeta2 1046 (by decide)).trans layout1.quotientCount
  have hRP2 : s2.indices 1049 = rp := (hMeta2 1049 (by decide)).trans layout1.dividendBuffer
  have jump2 := advance_execute code (373+2*code.length) s2
    (by simpa only [reciprocalStop] using stop2)
  let H : Polynomial ℂ := inverseApprox g.reverse K
  have hPow : P = 2^K := rfl
  have hHSupport : H.degree < (P : WithBot ℕ) := by
    rw [hPow]
    exact inverseApprox_degree g.reverse K
  have hInvPrecision : ReciprocalPrecision L g.reverse H :=
    precision_weaken L P g.reverse H l2 (by
      rw [hPow]
      exact monic_reverse_precision g hg K)
  have hLLeN : L ≤ N := Nat.sub_le _ _
  have hA2 : ∀ i < L, readComplex s2.memory rp i = (reflect (N-1) p).coeff i := by
    intro i hi
    have hMem := prefix_frame L rp wb (10*P+scratchWords P)
      (Or.inl (by dsimp [wb]; omega))
      (by simpa only [Nat.add_assoc, advanced] using mem2) i hi
    have hSource := revP1 i (lt_of_lt_of_le hi hLLeN)
    rw [truncate_coeff_below N _ i (lt_of_lt_of_le hi hLLeN)] at hSource
    exact hMem.trans hSource
  obtain ⟨t3, s3, ex3, stop3, pc3, space3, words3, mem3, ix3, re3, cost3⟩ :=
    NLANewtonQuotientMachine.quotientProgram_in_caller (beforeQuotient code) (afterQuotient code)
      (quotientStop code) code scratchWords clock backend P L wb rp pos2 l2
      (by dsimp [wb]; omega) (reflect (N-1) p) H hHSupport
      (advanced (373+2*code.length) s2)
      (by simp [advanced, beforeQuotient_length]) cap2 origin2
      (by simpa [advanced] using hL2) (by simpa [advanced] using hRP2) hA2 inv2
  rw [← program_as_quotient code] at ex3 stop3
  have hQuotIdentity : truncate L (reflect (L-1) (truncate L (reflect (N-1) p)*H)) = p /ₘ g :=
    NLANewtonQuotientMachine.quotient_from_truncated_product N p g H hg hp hInvPrecision
  have hQuot3 : ∀ i < P, readComplex s3.memory (wb+2*P) i = (p /ₘ g).coeff i := by
    simpa only [hQuotIdentity] using words3
  have hMeta3 (i : ℕ) (hi : 1037 ≤ i) : s3.indices i = s1.indices i :=
    (ix3 i (by omega)).trans ((advanced_indices _ s2 i (by omega)).trans (hMeta2 i hi))
  have jump3 := advance_execute code (503+3*code.length) s3
    (by simpa only [quotientStop] using stop3)
  have hOriginal (count source : ℕ) (hBefore : source+2*count ≤ B) :
      ∀ i < count, readComplex s3.memory source i = readComplex initial.memory source i := by
    intro i hi
    have h3 := prefix_frame count source wb (10*P+scratchWords P)
      (Or.inl (by dsimp [wb, rp]; omega))
      (by simpa only [Nat.add_assoc, advanced] using mem3) i hi
    have h2 := prefix_frame count source wb (10*P+scratchWords P)
      (Or.inl (by dsimp [wb, rp]; omega))
      (by simpa only [Nat.add_assoc, advanced] using mem2) i hi
    have h1 := prefix_frame count source B (2*M+2*N) (Or.inl hBefore)
      (by simpa only [Nat.add_assoc, M] using mem1) i hi
    exact h3.trans (h2.trans h1)
  have hG3 : ∀ i < M, readComplex s3.memory qsrc i = g.coeff i := by
    intro i hi
    exact (hOriginal M qsrc (by have hMLe : M ≤ Uq := eff1; omega) i hi).trans
      (hQWords i (lt_of_lt_of_le hi eff1))
  have hP3 : ∀ i < N, readComplex s3.memory psrc i = p.coeff i := by
    intro i hi
    exact (hOriginal N psrc hPBefore i hi).trans (hPWords i hi)
  have hNProduct : N ≤ 2*P-1 := dividend_count_le_product_count N g.natDegree P m2 l2
  have hQuotSupport : (p /ₘ g).degree < (P : WithBot ℕ) :=
    (NLANewtonQuotientMachine.quotient_support_all N p g hg hp).trans_le (by exact_mod_cast l2)
  have hGSupport : g.degree < (M : WithBot ℕ) := by
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self g.natDegree)
  obtain ⟨t4, final, ex4, stop4, pc4, space4, rem4, quot4, mem4, ix4, re4, cost4⟩ :=
    NLANewtonRemainderMachine.remainderProgram_in_caller (beforeRemainder code) [] .halt
      code scratchWords clock backend P M N wb qsrc psrc rp pos2 m2 hNProduct
      (by dsimp [wb]; omega) (by have hMLe : M ≤ Uq := eff1; dsimp only [rp]; omega)
      (by dsimp [rp]; omega) p g (p /ₘ g) hGSupport hQuotSupport
      (advanced (503+3*code.length) s3)
      (by simp [advanced, beforeRemainder_length]) space3.capacity space3.origin
      (by simpa [advanced, hMeta3 1045 (by decide), M] using layout1.count)
      (by simpa [advanced, hMeta3 1050 (by decide)] using layout1.dividendCount)
      (by simpa [advanced, hMeta3 1044 (by decide)] using layout1.divisorSource)
      (by simpa [advanced, hMeta3 1051 (by decide)] using layout1.dividendSource)
      (by simpa [advanced, hMeta3 1049 (by decide), rp, M] using layout1.dividendBuffer)
      hG3 hP3 hQuot3
  change execute (divisionProgram code) t4 (advanced (503+3*code.length) s3) = some final at ex4
  change Halted (divisionProgram code) final at stop4
  have e1 := NLAScalarTrialSelector.execute_trans _ t1 1 initial s1 _ ex1 jump1
  have e2 := NLAScalarTrialSelector.execute_trans _ (t1+1) t2 initial _ s2 e1 ex2
  have e3 := NLAScalarTrialSelector.execute_trans _ (t1+1+t2) 1 initial s2 _ e2 jump2
  have e4 := NLAScalarTrialSelector.execute_trans _ (t1+1+t2+1) t3 initial _ s3 e3 ex3
  have e5 := NLAScalarTrialSelector.execute_trans _ (t1+1+t2+1+t3) 1 initial s3 _ e4 jump3
  have e6 := NLAScalarTrialSelector.execute_trans _ (t1+1+t2+1+t3+1) t4 initial _ final e5 ex4
  refine ⟨_, final, e6, stop4, ?_, space4.capacity, space4.origin, ?_, ?_,
    m2, l2, pos2, size2, quot4, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [beforeRemainder_length] at pc4
    omega
  · exact (ix4 1043 (by decide)).trans ((advanced_indices _ s3 1043 (by decide)).trans
      ((hMeta3 1043 (by decide)).trans layout1.degree))
  · exact (ix4 1046 (by decide)).trans ((advanced_indices _ s3 1046 (by decide)).trans
      ((hMeta3 1046 (by decide)).trans layout1.quotientCount))
  · simpa only [modByMonic_eq_sub_mul_div] using rem4
  · intro addr hAddr
    change addr < B ∨ wb+10*P+scratchWords P ≤ addr at hAddr
    have hBR : B ≤ rp := by dsimp only [rp]; omega
    have hBW : B ≤ wb := by dsimp only [wb, rp]; omega
    have hR : addr < rp ∨ wb+10*P+scratchWords P ≤ addr := by
      rcases hAddr with h | h <;> omega
    have hW' : addr < wb ∨ wb+10*P+scratchWords P ≤ addr := by
      rcases hAddr with h | h <;> omega
    have hPrep : addr < B ∨ B+2*M+2*N ≤ addr := by
      change addr < B ∨ wb ≤ addr
      rcases hAddr with h | h <;> omega
    exact (mem4 addr hR).trans ((mem3 addr hW').trans ((mem2 addr hW').trans (mem1 addr hPrep)))
  · intro i hi
    exact (ix4 i (by omega)).trans ((advanced_indices _ s3 i (by omega)).trans
      ((hMeta3 i (by omega)).trans (ix1 i hi)))
  · intro i hi
    exact (re4 i hi).trans ((re3 i hi).trans ((re2 i hi).trans (re1 i (by omega))))
  · change t1+1+t2+1+t3+1+t4 ≤ K*(2*clock P+48*P+102)+2*clock P+95*P+52*N+11*L+23*Uq+3*K+366
    change t1 ≤ 23*Uq+11*N+50 at cost1
    change t2 ≤ K*(2*clock P+48*P+102)+38*P+3*K+125 at cost2
    omega

theorem divisionProgram_in_caller (before after : Program) (stop : Instruction)
    (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (N Uq psrc qsrc B : ℕ)
    (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*Uq ≤ B)
    (p g : Polynomial ℂ) (hg : g.Monic)
    (hp : p.degree < (N : WithBot ℕ)) (hDegree : g.degree < (Uq : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1041 = N) (hUq : initial.indices 1045 = Uq)
    (hPSource : initial.indices 1040 = psrc) (hQSource : initial.indices 1044 = qsrc)
    (hB : initial.indices 1047 = B)
    (hPWords : ∀ i < N, readComplex initial.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex initial.memory qsrc i = g.coeff i) :
    let M := g.natDegree+1
    let L := N-g.natDegree
    let P := workCapacity M L
    let K := Nat.clog 2 (max M L)
    let wb := B+2*M+2*N
    ∃ steps final, execute (embedProgram before (divisionProgram code) after stop) steps initial = some final ∧
      (embedProgram before (divisionProgram code) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(643+4*code.length) ∧
      final.indices 1024 = P ∧ final.indices 1026 = wb ∧
      final.indices 1043 = g.natDegree ∧ final.indices 1046 = L ∧
      M ≤ P ∧ L ≤ P ∧ 0 < P ∧ P < 2*max 1 (max M L) ∧
      (∀ i < P, readComplex final.memory (wb+2*P) i = (p /ₘ g).coeff i) ∧
      (∀ i < N, readComplex final.memory (B+2*M) i = (p %ₘ g).coeff i) ∧
      (∀ addr, addr < B ∨ wb+10*P+scratchWords P ≤ addr → final.memory addr = initial.memory addr) ∧
      (∀ i, 1053 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(2*clock P+48*P+102)+2*clock P+95*P+52*N+11*L+23*Uq+3*K+366 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hP, hW, hD, hL, hMP, hLP, hPos, hSize,
      hQ, hR, hMem, hIx, hReal, hCost⟩ :=
    divisionProgram_correct code scratchWords clock backend N Uq psrc qsrc B hPBefore hQBefore p g hg
      hp hDegree {initial with pc := 0} rfl hN hUq hPSource hQSource hB hPWords hQWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before (divisionProgram code) after stop t
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before (divisionProgram code) after stop final hHalt,
    congrArg (before.length+·) hPc, hP, hW, hD, hL, hMP, hLP, hPos, hSize,
    hQ, hR, hMem, hIx, hReal, hCost⟩

/-- Size absorption for the actual client clock; still conditional on the
backend clock T. This is not an asymptotic assertion about an absent backend. -/
theorem client_clock_capacity_bound (N Uq P K L : ℕ) (clock : ℕ → ℕ)
    (hN : N ≤ 2*P-1) (hL : L ≤ P) :
    K*(2*clock P+48*P+102)+2*clock P+95*P+52*N+11*L+23*Uq+3*K+366 ≤
      K*(2*clock P+48*P+102)+2*clock P+210*P+23*Uq+3*K+366 := by
  omega

end NLAFastMonicDivisionMachine

end
