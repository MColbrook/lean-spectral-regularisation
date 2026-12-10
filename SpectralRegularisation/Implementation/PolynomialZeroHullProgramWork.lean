module

/- The existing fixed164-entry dense hull scan already skips exact zero
   coefficients. This proves its full zero-prefix contract, without a
   zero-stripping pass or a supplied hull/partition witness at runtime. -/
public import SpectralRegularisation.Implementation.PolynomialHullProgramWork
public import SpectralRegularisation.Implementation.CoefficientSupportShiftWork
public import SpectralRegularisation.Implementation.RootZeroSplitWork

@[expose] public section

noncomputable section
namespace NLAPolynomialZeroHullProgram
open Polynomial DeterministicSpectralRegularisation NLAHullWordStack NLAHullCoefficientStream
open NLACoefficientHullMemory NLAHullCoefficientScanControl NLAHullCoefficientScanLoop
open NLAPolynomialHullProgram NLACoefficientSupportShift NLAHullIndexShift
open scoped BigOperators

theorem scanProgram_zero_hull (q : ℂ[X]) (zeros count inputBase stackBase : ℕ)
    (s : MachineState) (hpc : s.pc = 0) (hInputBase : s.indices 174 = inputBase)
    (hStackBase : s.indices 171 = stackBase) (hCount : s.indices 175 = zeros+count)
    (hDisjoint : inputBase+2*(zeros+count) ≤ stackBase ∨ stackBase+2*(zeros+count) ≤ inputBase)
    (hWords : CoefficientWords (Polynomial.X^zeros*q) s.memory inputBase (zeros+count))
    (hDegree : q.natDegree < count) (hq0 : q.coeff 0 ≠ 0) :
    ∃ steps final vertices, execute scanProgram steps s = some final ∧ Halted scanProgram final ∧
      final.pc = 163 ∧ final.indices 170 = vertices.length ∧ StackRep final.memory stackBase vertices ∧
      vertices.map toLogVertex = (NLACoefficientHull.coefficientHull q).map (shift zeros) ∧
      vertices.length ≤ zeros+count ∧
      (∀ v ∈ vertices, 0 < v.2 ∧ v.1 < zeros+count ∧
        v.2 = Complex.normSq ((Polynomial.X^zeros*q).coeff v.1)) ∧
      StackFrame stackBase (zeros+count) s final ∧ IndexFrame s final ∧ RegisterFrame s final ∧
      steps ≤ 200*(zeros+count+1)*(Nat.clog 2 (zeros+count+1)+1) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hPosition,hLength,hRep,hMemory,hIx,hReg,ht⟩ :=
    scanProgram_correct inputBase stackBase (zeros+count) s hpc hInputBase hStackBase hCount hDisjoint
  let points := supportVertices s.memory inputBase 0 (zeros+count)
  let vertices := scanWords points []
  have hSupport := supportVertices_length s.memory inputBase 0 (zeros+count)
  have hLengthBound : vertices.length ≤ zeros+count := by
    have h := scanWords_length_le points []
    simp only [List.length_nil,Nat.zero_add] at h
    exact h.trans hSupport
  refine ⟨ticks,final,vertices,hRun,hHalt,hPc,hLength,hRep,
    scanned_hull_shift q s.memory inputBase zeros count hWords hDegree hq0,hLengthBound,?_,hMemory,hIx,hReg,ht⟩
  intro v hv
  have hInPoints : v ∈ points := (scanWords_contains points [] v hv).resolve_right (by simp)
  have hPositive := supportVertices_positive s.memory inputBase 0 (zeros+count) v hInPoints
  have hBound := supportVertices_bounds s.memory inputBase 0 (zeros+count) v hInPoints
  refine ⟨hPositive,by omega,?_⟩
  change v ∈ supportVertices s.memory inputBase 0 (zeros+count) at hInPoints
  rw [support_reconstruct] at hInPoints
  obtain ⟨i,hi,hvEq⟩ := List.mem_map.mp hInPoints
  have hiBound := (support_index_mem s.memory inputBase 0 (zeros+count) i).mp hi
  subst v
  exact squareWord_of_coefficients _ s.memory inputBase (zeros+count) i hWords (by omega)

theorem scanProgram_zero_hull_in_caller (before after : Program) (stop : Instruction)
    (q : ℂ[X]) (zeros count inputBase stackBase : ℕ)
    (s : MachineState) (hpc : s.pc = before.length) (hInputBase : s.indices 174 = inputBase)
    (hStackBase : s.indices 171 = stackBase) (hCount : s.indices 175 = zeros+count)
    (hDisjoint : inputBase+2*(zeros+count) ≤ stackBase ∨ stackBase+2*(zeros+count) ≤ inputBase)
    (hWords : CoefficientWords (Polynomial.X^zeros*q) s.memory inputBase (zeros+count))
    (hDegree : q.natDegree < count) (hq0 : q.coeff 0 ≠ 0) :
    ∃ steps final vertices, execute (embedProgram before scanProgram after stop) steps s = some final ∧
      (embedProgram before scanProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+163 ∧ final.indices 170 = vertices.length ∧ StackRep final.memory stackBase vertices ∧
      vertices.map toLogVertex = (NLACoefficientHull.coefficientHull q).map (shift zeros) ∧
      vertices.length ≤ zeros+count ∧
      (∀ v ∈ vertices, 0 < v.2 ∧ v.1 < zeros+count ∧
        v.2 = Complex.normSq ((Polynomial.X^zeros*q).coeff v.1)) ∧
      StackFrame stackBase (zeros+count) s final ∧ IndexFrame s final ∧ RegisterFrame s final ∧
      steps ≤ 200*(zeros+count+1)*(Nat.clog 2 (zeros+count+1)+1) := by
  obtain ⟨t,final,vertices,hRun,hHalt,hPc,hLength,hRep,hHull,hBound,hWordsF,hMemory,hIx,hReg,ht⟩ :=
    scanProgram_zero_hull q zeros count inputBase stackBase {s with pc := 0} rfl
      hInputBase hStackBase hCount hDisjoint hWords hDegree hq0
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before scanProgram after stop t {s with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t,relocateState before.length final,vertices,hAll,
    embedProgram_halt_target before scanProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hLength,hRep,hHull,hBound,hWordsF,?_,?_,?_,ht⟩
  · intro address hAddress;exact hMemory address hAddress
  · intro i hi hn;exact hIx i hi hn
  · intro i hi hn;exact hReg i hi hn

/-- The partition is derived from all ordinary roots, including the all-zero
    and empty cases. These roots are mathematical interpretation only. -/
theorem scanProgram_powered_roots {m : ℕ} (roots : Fin m → ℂ) (N : ℕ) (hN : 0 < N)
    (inputBase stackBase : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hInputBase : s.indices 174 = inputBase) (hStackBase : s.indices 171 = stackBase)
    (hCount : s.indices 175 = m+1)
    (hDisjoint : inputBase+2*(m+1) ≤ stackBase ∨ stackBase+2*(m+1) ≤ inputBase)
    (hWords : CoefficientWords (∏ j, (Polynomial.X-Polynomial.C (roots j^N))) s.memory inputBase (m+1)) :
    ∃ steps final vertices, execute scanProgram steps s = some final ∧ Halted scanProgram final ∧
      final.pc = 163 ∧ final.indices 170 = vertices.length ∧ StackRep final.memory stackBase vertices ∧
      vertices.map toLogVertex = (NLACoefficientHull.coefficientHull (NLARootZeroSplit.powerFactor roots N)).map
        (shift (NLARootZeroSplit.zeroCount roots)) ∧
      vertices.length ≤ m+1 ∧
      (∀ v ∈ vertices, 0 < v.2 ∧ v.1 < m+1 ∧
        v.2 = Complex.normSq ((∏ j, (Polynomial.X-Polynomial.C (roots j^N))).coeff v.1)) ∧
      StackFrame stackBase (m+1) s final ∧ IndexFrame s final ∧ RegisterFrame s final ∧
      steps ≤ 200*(m+2)*(Nat.clog 2 (m+2)+1) := by
  have hCountEq : NLARootZeroSplit.zeroCount roots+((NLARootZeroSplit.nonzeroIndices roots).card+1) = m+1 := by
    have h := NLARootZeroSplit.count_balance roots;omega
  have hWords' := hWords
  rw [NLARootZeroSplit.powered_factorization roots N hN,←hCountEq] at hWords'
  have h := scanProgram_zero_hull (NLARootZeroSplit.powerFactor roots N)
    (NLARootZeroSplit.zeroCount roots) ((NLARootZeroSplit.nonzeroIndices roots).card+1) inputBase stackBase
    s hpc hInputBase hStackBase (hCount.trans hCountEq.symm)
    (by simpa only [hCountEq] using hDisjoint) hWords'
    (by rw [NLARootZeroSplit.powerFactor_natDegree];omega) (NLARootZeroSplit.powerFactor_constant_ne_zero roots N)
  simpa only [hCountEq,←NLARootZeroSplit.powered_factorization roots N hN,
    show m+1+1 = m+2 by omega] using h

end NLAPolynomialZeroHullProgram
end
