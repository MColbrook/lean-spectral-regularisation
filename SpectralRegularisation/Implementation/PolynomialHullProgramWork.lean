module

public import SpectralRegularisation.Implementation.CoefficientHullMemoryWork
public import SpectralRegularisation.Implementation.HullCoefficientScanLoopWork

@[expose] public section

noncomputable section

namespace NLAPolynomialHullProgram

open Polynomial DeterministicSpectralRegularisation NLAHullWordStack NLAHullCoefficientStream
open NLACoefficientHullMemory NLAHullCoefficientScanControl NLAHullCoefficientScanLoop

theorem scanWords_contains (points stack : List WordVertex) (v : WordVertex)
    (hv : v ∈ scanWords points stack) : v ∈ points ∨ v ∈ stack := by
  induction points generalizing stack with
  | nil => exact Or.inr hv
  | cons a rest ih =>
    rcases ih (insertWord stack a) hv with hRest|hInserted
    · exact Or.inl (List.mem_cons_of_mem a hRest)
    · rcases insertWord_contains stack a v hInserted with rfl|hStack
      · exact Or.inl (by simp)
      · exact Or.inr hStack

theorem scanWords_positive (points stack : List WordVertex)
    (hPoints : ∀ v ∈ points, 0 < v.2) (hStack : ∀ v ∈ stack, 0 < v.2) :
    ∀ v ∈ scanWords points stack, 0 < v.2 := by
  intro v hv
  rcases scanWords_contains points stack v hv with hPointsV|hStackV
  · exact hPoints v hPointsV
  · exact hStack v hStackV

theorem scanWords_length_le (points stack : List WordVertex) :
    (scanWords points stack).length ≤ stack.length+points.length := by
  have h := scanWords_length_balance points stack
  omega

/-- One finite ordinary-field program computes the exact source polynomial
    coefficient hull, stored as paired natural-index/norm-square words.
    The polynomial, support and log vertices are mathematical interpretations
    of ordinary input words and are never supplied as machine oracles. -/
theorem scanProgram_polynomial_hull (p : ℂ[X]) (inputBase stackBase count : ℕ)
    (s : MachineState) (hpc : s.pc = 0) (hInputBase : s.indices 174 = inputBase)
    (hStackBase : s.indices 171 = stackBase) (hCount : s.indices 175 = count)
    (hDisjoint : inputBase+2*count ≤ stackBase ∨ stackBase+2*count ≤ inputBase)
    (hWords : CoefficientWords p s.memory inputBase count) (hDegree : p.natDegree < count)
    (hp0 : p.coeff 0 ≠ 0) :
    ∃ steps final vertices, execute scanProgram steps s = some final ∧ Halted scanProgram final ∧
      final.pc = 163 ∧ final.indices 170 = vertices.length ∧ StackRep final.memory stackBase vertices ∧
      vertices.map toLogVertex = NLACoefficientHull.coefficientHull p ∧ vertices.length ≤ count ∧
      (∀ v ∈ vertices, 0 < v.2 ∧ v.1 < count ∧ v.2 = Complex.normSq (p.coeff v.1)) ∧
      StackFrame stackBase count s final ∧ IndexFrame s final ∧ RegisterFrame s final ∧
      steps ≤ 200*(count+1)*(Nat.clog 2 (count+1)+1) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hPosition,hLength,hRep,hMemory,hIx,hReg,ht⟩ :=
    scanProgram_correct inputBase stackBase count s hpc hInputBase hStackBase hCount hDisjoint
  let points := supportVertices s.memory inputBase 0 count
  let vertices := scanWords points []
  have hSupport := supportVertices_length s.memory inputBase 0 count
  have hLengthBound : vertices.length ≤ count := by
    have h := scanWords_length_le points []
    simp only [List.length_nil,Nat.zero_add] at h
    exact h.trans hSupport
  refine ⟨ticks,final,vertices,hRun,hHalt,hPc,hLength,hRep,
    scanned_hull_eq p s.memory inputBase count hWords hDegree hp0,hLengthBound,?_,hMemory,hIx,hReg,ht⟩
  intro v hv
  have hInPoints : v ∈ points := (scanWords_contains points [] v hv).resolve_right (by simp)
  have hPositive := supportVertices_positive s.memory inputBase 0 count v hInPoints
  have hBound := supportVertices_bounds s.memory inputBase 0 count v hInPoints
  refine ⟨hPositive,by omega,?_⟩
  change v ∈ supportVertices s.memory inputBase 0 count at hInPoints
  rw [support_reconstruct] at hInPoints
  obtain ⟨i,hi,hvEq⟩ := List.mem_map.mp hInPoints
  have hiBound := (support_index_mem s.memory inputBase 0 count i).mp hi
  subst v
  exact squareWord_of_coefficients p s.memory inputBase count i hWords (by omega)

theorem scanProgram_polynomial_hull_in_caller (before after : Program) (stop : Instruction)
    (p : ℂ[X]) (inputBase stackBase count : ℕ)
    (s : MachineState) (hpc : s.pc = before.length) (hInputBase : s.indices 174 = inputBase)
    (hStackBase : s.indices 171 = stackBase) (hCount : s.indices 175 = count)
    (hDisjoint : inputBase+2*count ≤ stackBase ∨ stackBase+2*count ≤ inputBase)
    (hWords : CoefficientWords p s.memory inputBase count) (hDegree : p.natDegree < count)
    (hp0 : p.coeff 0 ≠ 0) :
    ∃ steps final vertices, execute (embedProgram before scanProgram after stop) steps s = some final ∧
      (embedProgram before scanProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+163 ∧ final.indices 170 = vertices.length ∧ StackRep final.memory stackBase vertices ∧
      vertices.map toLogVertex = NLACoefficientHull.coefficientHull p ∧ vertices.length ≤ count ∧
      (∀ v ∈ vertices, 0 < v.2 ∧ v.1 < count ∧ v.2 = Complex.normSq (p.coeff v.1)) ∧
      StackFrame stackBase count s final ∧ IndexFrame s final ∧ RegisterFrame s final ∧
      steps ≤ 200*(count+1)*(Nat.clog 2 (count+1)+1) := by
  obtain ⟨t,final,vertices,hRun,hHalt,hPc,hLength,hRep,hHull,hBound,hWordsF,hMemory,hIx,hReg,ht⟩ :=
    scanProgram_polynomial_hull p inputBase stackBase count {s with pc := 0} rfl
      hInputBase hStackBase hCount hDisjoint hWords hDegree hp0
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before scanProgram after stop t {s with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t,relocateState before.length final,vertices,hAll,
    embedProgram_halt_target before scanProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hLength,hRep,hHull,hBound,hWordsF,?_,?_,?_,ht⟩
  · intro address hAddress
    exact hMemory address hAddress
  · intro i hi hn
    exact hIx i hi hn
  · intro i hi hn
    exact hReg i hi hn

end NLAPolynomialHullProgram

end
