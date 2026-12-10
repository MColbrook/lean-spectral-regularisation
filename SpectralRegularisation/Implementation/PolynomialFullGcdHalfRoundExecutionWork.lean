module

public import SpectralRegularisation.Implementation.PolynomialFullGcdHalfRoundProgramWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontFastRangesWork

@[expose] public section

/-! Actual raw half round used by the outer full-GCD controller. The
HGCD matrix is computed, then applied and scanned; no matrix/output table,
normalized size, arena bound, child trace or cost certificate is supplied. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialFullGcdHalfRoundExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialHalfGcdRawFrontAllocation NLAPolynomialHalfGcdRawFrontRate
open NLAPolynomialHalfGcdProductGrowth NLAPolynomialHalfGcdRawFrontFastRanges
open NLAPolynomialFullGcdHalfRoundProgram NLAPolynomialFullGcdHalfApplyExecution
open NLAPolynomialFirstReturn (sequence_execute)
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] run

theorem halfRoundProgram_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 2000 = N) (hM : initial.indices 2001 = M)
    (hF : initial.indices 2002 = sourceF) (hG : initial.indices 2003 = sourceG)
    (hA : initial.indices 2004 = arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i = g.coeff i) :
    let P := f.natDegree+1
    let E := arena+allocatedBound (2^power) N M f+39*P
    let stride := (4+67*(2^power))*P
    let C := (halfPair f g).1
    let D := (halfPair f g).2
    ∃ ticks final,execute (halfRoundProgram power) ticks initial = some final ∧ Halted (halfRoundProgram power) final ∧
      final.indices 0 = C.natDegree+1 ∧ final.indices 1 = (if D = 0 then 0 else D.natDegree+1) ∧
      final.indices 0 ≤ P ∧ final.indices 1 ≤ P/2 ∧
      final.indices 15 = E+12*P ∧ final.indices 16 = E+12*P+2*stride ∧ final.indices 17 = E+12*P+4*stride ∧
      (∀ i < final.indices 0,readComplex final.memory (final.indices 15) i = C.coeff i) ∧
      (∀ i < final.indices 1,readComplex final.memory (final.indices 16) i = D.coeff i) ∧
      0 < final.indices 19 ∧ final.indices 19 ≤ P ∧ final.indices 18+8*final.indices 19 ≤ E ∧
      TransformWords final.memory (final.indices 18) (final.indices 19) (halfTransform f g) ∧
      (∀ j < 4,(NLAPolynomialMatrixJoin.entry (halfTransform f g) j).degree < (final.indices 19 : WithBot ℕ)) ∧
      word final 48 49 = NLAPolynomialResultantPrefix.prefixWeight (P/2) f g ∧
      determinant (halfTransform f g) = Polynomial.C (word final 52 53) ∧
      (∀ x,x < arena ∨ final.indices 17 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i,12030 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i,54 ≤ i → final.registers i = initial.registers i) ∧
      (ticks:ℝ) ≤ rawRateConstant power*((Nat.clog 2 (N+M+1):ℝ)+1)^2*((N+M:ℕ):ℝ)^exponent power+
        (4*NLAToomRootExecution.rootClock (2^power) P+250*P+444 : ℕ) := by
  classical
  dsimp only
  let P := f.natDegree+1
  let E := arena+allocatedBound (2^power) N M f+39*P
  let stride := (4+67*(2^power))*P
  let ready := run sourceAssignments initial
  have sourceMeta (i : ℕ) (h0 : i ≠ 12000) (h1 : i ≠ 12001) (hz : i ≠ 12020) :
      ready.indices i = initial.indices i := source_index initial i h0 h1 hz
  have memoryReady : ready.memory = initial.memory := run_memory _ _
  obtain ⟨srcF,srcG,_⟩ := source_values initial
  obtain ⟨tr,r,er,hr,out,lower,upper,costR⟩ := frontend_fast_ranges_correct power N M sourceF sourceG arena hPower
    f g hf hg hNonzero hOrder {ready with pc := 0} rfl
    ((sourceMeta _ (by decide) (by decide) (by decide)).trans hN)
    ((sourceMeta _ (by decide) (by decide) (by decide)).trans hM)
    ((sourceMeta _ (by decide) (by decide) (by decide)).trans hF)
    ((sourceMeta _ (by decide) (by decide) (by decide)).trans hG)
    ((sourceMeta _ (by decide) (by decide) (by decide)).trans hA)
    hFBefore hGBefore (by simpa only [memoryReady] using hFWords) (by simpa only [memoryReady] using hGWords)
  have hk : 2 ≤ 2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
  have hP : 0 < P := by dsimp [P];omega
  have pN : P ≤ N := by
    rw [degree_eq_natDegree hNonzero] at hf
    exact_mod_cast hf
  let m := if g = 0 then 0 else g.natDegree+1
  have mM : m ≤ M := by
    dsimp [m]
    split_ifs with hz
    · omega
    · have d : g.natDegree < M := by rw [degree_eq_natDegree hz] at hg;exact_mod_cast hg
      omega
  have mP : m ≤ P := by dsimp [m,P];split_ifs <;> omega
  have fSupport : f.degree < (P : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self f.natDegree)
  have gSupport : g.degree < (m : WithBot ℕ) := by
    dsimp [m]
    split_ifs with hz
    · simp [hz]
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self g.natDegree)
  have rEnd : r.indices 17 = E := out.workspace_end
  have arenaE : arena ≤ E := by dsimp [E];omega
  have matrixWords : TransformWords r.memory (r.indices 15) (r.indices 0) (halfTransform f g) := out.transform_words
  have sourceR (base count : ℕ) (before : base+2*count ≤ arena) :
      ∀ i < count,readComplex r.memory base i = readComplex initial.memory base i := by
    intro i hi
    apply NLAPolynomialPadCopy.readComplex_congr
    · exact (out.memory _ (Or.inl (by omega))).trans (congrFun memoryReady _)
    · exact (out.memory _ (Or.inl (by omega))).trans (congrFun memoryReady _)
  have rFWords : ∀ i < P,readComplex r.memory sourceF i = f.coeff i := by
    intro i hi
    exact (sourceR sourceF N hFBefore i (by omega)).trans (hFWords i (by omega))
  have rGWords : ∀ i < m,readComplex r.memory sourceG i = g.coeff i := by
    intro i hi
    exact (sourceR sourceG M hGBefore i (by omega)).trans (hGWords i (by omega))
  have rFS : r.indices 12000 = sourceF :=
    (out.high_indices _ (by decide)).trans (srcF.trans hF)
  have rGS : r.indices 12001 = sourceG :=
    (out.high_indices _ (by decide)).trans (srcG.trans hG)
  have matrixBefore : r.indices 15+8*r.indices 0 ≤ E := by simpa only [rEnd] using upper
  obtain ⟨ta,w,ea,ha,nF,mF,nBound,mBound,_,cptr,dptr,endW,matW,tW,wordsC,wordsD,_,_,memA,ixA,regA,costA⟩ :=
    half_applyProgram_correct (2^power) P m (r.indices 0) (r.indices 15) sourceF sourceG E
      hk hP mP out.count_bound f g hNonzero hOrder rfl
      (by simpa only [NLAPolynomialMatrixJoin.entry,halfTransform] using out.transform_support 0 (by decide))
      (by simpa only [NLAPolynomialMatrixJoin.entry,halfTransform] using out.transform_support 1 (by decide))
      (by simpa only [NLAPolynomialMatrixJoin.entry,halfTransform] using out.transform_support 2 (by decide))
      (by simpa only [NLAPolynomialMatrixJoin.entry,halfTransform] using out.transform_support 3 (by decide))
      fSupport gSupport matrixBefore (by omega) (by omega) {r with pc := 0} rfl rfl rfl rEnd
      out.discovered_first out.discovered_second rFS rGS matrixWords rFWords rGWords
  have progress := NLAPolynomialFullGcdHalfProgress.half_count_progress f g hOrder
    (w.indices 0) (w.indices 1) nF mF
  have wordKeep (re im : ℕ) (hre : 40 ≤ re) (him : 40 ≤ im) : word w re im = word r re im := by
    apply Complex.ext
    · exact regA re hre
    · exact regA im him
  have matrixRetained : TransformWords w.memory (r.indices 15) (r.indices 0) (halfTransform f g) := by
    rcases matrixWords with ⟨wa,wb,wc,wd⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      exact (NLAPolynomialPadCopy.readComplex_congr _ _ (memA _ (Or.inl (by omega)))
        (memA _ (Or.inl (by omega)))).trans (wa i hi)
    · intro i hi
      exact (NLAPolynomialPadCopy.readComplex_congr _ _ (memA _ (Or.inl (by omega)))
        (memA _ (Or.inl (by omega)))).trans (wb i hi)
    · intro i hi
      exact (NLAPolynomialPadCopy.readComplex_congr _ _ (memA _ (Or.inl (by omega)))
        (memA _ (Or.inl (by omega)))).trans (wc i hi)
    · intro i hi
      exact (NLAPolynomialPadCopy.readComplex_congr _ _ (memA _ (Or.inl (by omega)))
        (memA _ (Or.inl (by omega)))).trans (wd i hi)
  obtain ⟨es,hs,_⟩ := program_correct sourceAssignments initial hpc
  have inner := sequence_execute (NLAPolynomialHalfGcdRawFrontProgram.frontendProgram (2^power))
    (NLAPolynomialFullGcdApplyProgram.applyProgram (2^power)) tr ta {ready with pc := 0} r w er hr ea ha
  have whole := sequence_execute (program sourceAssignments)
    (NLAPolynomialFirstReturn.sequence (NLAPolynomialHalfGcdRawFrontProgram.frontendProgram (2^power))
      (NLAPolynomialFullGcdApplyProgram.applyProgram (2^power))) 3 (tr+1+ta) initial ready
      (relocateState (NLAPolynomialHalfGcdRawFrontProgram.frontendProgram (2^power)).length w) es hs inner.1 inner.2
  refine ⟨3+1+(tr+1+ta),_,whole.1,whole.2,nF,mF,progress.1,progress.2,cptr,dptr,endW,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact wordsC i (hi.trans_le nBound)
  · intro i hi
    exact wordsD i (hi.trans_le mBound)
  · change 0 < w.indices 19
    rw [tW]
    exact out.count_positive
  · change w.indices 19 ≤ f.natDegree+1
    rw [tW]
    exact out.count_bound
  · change w.indices 18+8*w.indices 19 ≤ E
    rw [matW,tW]
    exact matrixBefore
  · change TransformWords w.memory (w.indices 18) (w.indices 19) (halfTransform f g)
    rw [matW,tW]
    exact matrixRetained
  · intro j hj
    change (NLAPolynomialMatrixJoin.entry (halfTransform f g) j).degree < (w.indices 19 : WithBot ℕ)
    rw [tW]
    exact out.transform_support j hj
  · change word w 48 49 = NLAPolynomialResultantPrefix.prefixWeight ((f.natDegree+1)/2) f g
    rw [wordKeep 48 49 (by decide) (by decide)]
    exact out.weight
  · change determinant (halfTransform f g) = Polynomial.C (word w 52 53)
    rw [wordKeep 52 53 (by decide) (by decide)]
    exact out.determinant
  · intro x hx
    change w.memory x = initial.memory x
    change x < arena ∨ w.indices 17 ≤ x at hx
    rw [endW] at hx
    have ma := memA x (by omega)
    have mr := out.memory x (by rw [rEnd];omega)
    exact ma.trans (mr.trans (congrFun memoryReady x))
  · intro i hi
    exact (ixA i (by omega)).trans ((out.high_indices i (by omega)).trans
      (source_index initial i (by omega) (by omega) (by omega)))
  · intro i hi
    exact (regA i (by omega)).trans ((out.high_registers i hi).trans (congrFun (run_reals sourceAssignments initial) i))
  · have castA : (ta:ℝ) ≤ (4*NLAToomRootExecution.rootClock (2^power) P+250*P+439:ℕ) := by exact_mod_cast costA
    have total : ((3+1+(tr+1+ta):ℕ):ℝ) = (tr:ℝ)+(ta:ℝ)+5 := by push_cast;ring
    have plusFive : ((4*NLAToomRootExecution.rootClock (2^power) P+250*P+444:ℕ):ℝ) =
        ((4*NLAToomRootExecution.rootClock (2^power) P+250*P+439:ℕ):ℝ)+5 := by push_cast;ring
    rw [total,plusFive]
    linarith only [costR,castA]

end NLAPolynomialFullGcdHalfRoundExecution
end
