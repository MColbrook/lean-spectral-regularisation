module

public import SpectralRegularisation.Implementation.UniformGramInverseRootProgramWork

@[expose] public section

noncomputable section
namespace NLAUniformGramInverseRootSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformGramInverseRootProgram NLAPositiveInverseLayout

def freshBase (n a out : ℕ) : ℕ := max (a+2*n*n) (out+2*n*n)
def transposeBase (n N a out : ℕ) : ℕ := freshBase n a out+4*N*N
def gramBase (n N a out : ℕ) : ℕ := freshBase n a out+6*N*N
def rootStack (q R n N a out : ℕ) : ℕ := arenaEnd q R (gramBase n N a out) N
def recoveryBase (q R n N level a out : ℕ) : ℕ := rootStack q R n N a out+3*level

structure Caches (q R n N level a out : ℕ) (s : MachineState) : Prop where
  rawOrder : s.indices 1250 = n
  rawSource : s.indices 1251 = a
  rawOutput : s.indices 1252 = out
  fresh : s.indices 1253 = freshBase n a out
  capacity : s.indices 1254 = N
  height : s.indices 1255 = level
  square : s.indices 1256 = N*N
  coefficient : s.indices 1257 = arenaCoefficient q R
  gram : s.indices 1258 = gramBase n N a out
  stack : s.indices 1259 = rootStack q R n N a out
  recovery : s.indices 1260 = recoveryBase q R n N level a out
  transpose : s.indices 1261 = transposeBase n N a out
  inverse : s.indices 1262 = output (gramBase n N a out) N

theorem Caches.with_pc {q R n N level a out : ℕ} {s : MachineState}
    (h : Caches q R n N level a out s) (pc : ℕ) : Caches q R n N level a out {s with pc := pc} := by
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩

theorem Caches.transfer {q R n N level a out : ℕ} {s t : MachineState}
    (h : Caches q R n N level a out s) (hi : ∀ i, 1250 ≤ i → i ≤ 1262 → t.indices i = s.indices i) :
    Caches q R n N level a out t := by
  constructor
  · exact (hi 1250 (by decide) (by decide)).trans h.rawOrder
  · exact (hi 1251 (by decide) (by decide)).trans h.rawSource
  · exact (hi 1252 (by decide) (by decide)).trans h.rawOutput
  · exact (hi 1253 (by decide) (by decide)).trans h.fresh
  · exact (hi 1254 (by decide) (by decide)).trans h.capacity
  · exact (hi 1255 (by decide) (by decide)).trans h.height
  · exact (hi 1256 (by decide) (by decide)).trans h.square
  · exact (hi 1257 (by decide) (by decide)).trans h.coefficient
  · exact (hi 1258 (by decide) (by decide)).trans h.gram
  · exact (hi 1259 (by decide) (by decide)).trans h.stack
  · exact (hi 1260 (by decide) (by decide)).trans h.recovery
  · exact (hi 1261 (by decide) (by decide)).trans h.transpose
  · exact (hi 1262 (by decide) (by decide)).trans h.inverse

theorem setup_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n a out : ℕ) (s : MachineState)
    (hN : s.indices 1300 = n) (hA : s.indices 1301 = a) (hOut : s.indices 1302 = out) :
    ∃ final, ChainExecution ((rootSources scheme).take 4) s (3*Nat.clog 2 n+39) final ∧
      Caches q R n (2^(Nat.clog 2 n)) (Nat.clog 2 n) a out final ∧
      final.indices 1110 = 0 ∧ final.indices 1111 = 1 ∧ final.indices 1112 = 2 ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) := by
  let prepared := run initialAssignments {s with pc := 0}
  obtain ⟨heInit,hhInit,hpInit⟩ := program_correct initialAssignments {s with pc := 0} rfl
  have prepValue : prepared.indices 1250 = n ∧ prepared.indices 1251 = a ∧ prepared.indices 1252 = out ∧
      prepared.indices 1264 = a+2*n*n ∧ prepared.indices 1265 = out+2*n*n ∧
      prepared.indices 1110 = 0 ∧ prepared.indices 1111 = 1 ∧ prepared.indices 1112 = 2 ∧ prepared.indices 1004 = n := by
    simp [prepared,initialAssignments,run,applyAssignment,value,destination,hN,hA,hOut,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  obtain ⟨allocated,heMax,hhMax,hpMax,hFresh,hmMax,hrMax,hiMax⟩ := maximumProgram_correct (a+2*n*n) (out+2*n*n)
    {prepared with pc := 0} rfl prepValue.2.2.2.1 prepValue.2.2.2.2.1 prepValue.2.2.2.2.2.1
  have hMaxN : allocated.indices 1004 = n := (hiMax 1004 (by decide)).trans prepValue.2.2.2.2.2.2.2.2
  obtain ⟨heCapacity,hhCapacity,hCapacity,hLevel,hCover,hCapBound,hmCapacity,hrCapacity,hiCapacity⟩ :=
    NLAMatrixRadixPadding.paddingProgram_correct 2 n (by decide) {allocated with pc := 0} rfl hMaxN
  let capacity := NLAMatrixRadixPadding.finalState {allocated with pc := 0} 2 n
  change capacity.indices 64 = _ at hCapacity
  change capacity.indices 1051 = _ at hLevel
  have capIndex (i : ℕ) (hI : i ∉ [64,1051,1052,1053]) (hMax : i ≠ 1253) :
      capacity.indices i = prepared.indices i := (hiCapacity i hI).trans (hiMax i hMax)
  have hCapFresh : capacity.indices 1253 = freshBase n a out :=
    (hiCapacity 1253 (by decide)).trans hFresh
  let result := run (layoutAssignments q R) {capacity with pc := 0}
  obtain ⟨heLayout,hhLayout,hpLayout⟩ := program_correct (layoutAssignments q R) {capacity with pc := 0} rfl
  have hn : capacity.indices 1250 = n := (capIndex 1250 (by decide) (by decide)).trans prepValue.1
  have ha : capacity.indices 1251 = a := (capIndex 1251 (by decide) (by decide)).trans prepValue.2.1
  have ho : capacity.indices 1252 = out := (capIndex 1252 (by decide) (by decide)).trans prepValue.2.2.1
  have hz : capacity.indices 1110 = 0 := (capIndex 1110 (by decide) (by decide)).trans prepValue.2.2.2.2.2.1
  have hOne : capacity.indices 1111 = 1 := (capIndex 1111 (by decide) (by decide)).trans prepValue.2.2.2.2.2.2.1
  have hTwo : capacity.indices 1112 = 2 := (capIndex 1112 (by decide) (by decide)).trans prepValue.2.2.2.2.2.2.2.1
  have hCaches : Caches q R n (2^(Nat.clog 2 n)) (Nat.clog 2 n) a out result := by
    constructor <;> simp [result,layoutAssignments,run,applyAssignment,value,destination,hn,ha,ho,hz,hOne,hTwo,
      hCapacity,hLevel,hCapFresh,rootStack,recoveryBase,transposeBase,gramBase,output,slot,NLAPositiveInverseLayout.arenaEnd,
      Nat.mul_assoc] <;> ring
  have hResultZero : result.indices 1110 = 0 := by
    simpa [result,layoutAssignments,run,applyAssignment,value,destination] using hz
  have hResultOne : result.indices 1111 = 1 := by
    simpa [result,layoutAssignments,run,applyAssignment,value,destination] using hOne
  have hResultTwo : result.indices 1112 = 2 := by
    simpa [result,layoutAssignments,run,applyAssignment,value,destination] using hTwo
  have hTail := ChainExecution.cons (program (layoutAssignments q R)) [] capacity result result 17 0 heLayout hhLayout (ChainExecution.nil result)
  have hCapacityTail := ChainExecution.cons (NLAMatrixRadixPadding.paddingProgram 2) _ allocated capacity result
    (3*Nat.clog 2 n+5) _ heCapacity hhCapacity hTail
  have hMaxTail := ChainExecution.cons maximumProgram _ prepared allocated result 2 _ heMax hhMax hCapacityTail
  have hTrace := ChainExecution.cons (program initialAssignments) _ s prepared result 11 _ heInit hhInit hMaxTail
  refine ⟨result,?_,hCaches,hResultZero,hResultOne,hResultTwo,?_,?_,?_⟩
  · change ChainExecution [program initialAssignments,maximumProgram,NLAMatrixRadixPadding.paddingProgram 2,
      program (layoutAssignments q R)] s (3*Nat.clog 2 n+39) result
    simpa only [
      show 11+1+(2+1+(3*Nat.clog 2 n+5+1+(17+1+0))) = 3*Nat.clog 2 n+39 by omega] using hTrace
  · change (run (layoutAssignments q R) {capacity with pc := 0}).memory = s.memory
    rw [run_memory,hmCapacity,hmMax]
    exact run_memory _ _
  · change (run (layoutAssignments q R) {capacity with pc := 0}).registers = s.registers
    rw [run_reals,hrCapacity,hrMax]
    exact run_reals _ _
  · intro i hi
    have hLayout : result.indices i = capacity.indices i := by
      apply run_index_outside
      simp [layoutAssignments,destination]
      omega
    have hInitial : prepared.indices i = s.indices i := by
      apply run_index_outside
      simp [initialAssignments,destination]
      omega
    exact hLayout.trans ((capIndex i (by simp;omega) (by omega)).trans hInitial)

end NLAUniformGramInverseRootSetup
