module

public import SpectralRegularisation.Implementation.PositiveInverseBackendWork
public import SpectralRegularisation.Implementation.IdentityPaddingProgramWork

@[expose] public section

noncomputable section
namespace NLAUniformGramInverseRootProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAPositiveInverseLayout

/-- Runtime inputs are n/source/output in1300..1302. Persistent root caches
1250..1262 are protected by the inverse core and all matrix/array kernels. -/
def initialAssignments : List Assignment := [
  .literal 1110 0,.literal 1111 1,.literal 1112 2,
  .add 1250 1300 1110,.add 1251 1301 1110,.add 1252 1302 1110,
  .mul 1263 1250 1250,.mul 1263 1263 1112,
  .add 1264 1251 1263,.add 1265 1252 1263,.add 1004 1250 1110]

def maximumProgram : Program := [
  .indexBranchLT 1264 1265 1 2,.indexAdd 1253 1265 1110 3,.indexAdd 1253 1264 1110 3,.halt]

theorem maximumProgram_correct (a b : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (ha : s.indices 1264 = a) (hb : s.indices 1265 = b) (hz : s.indices 1110 = 0) :
    ∃ final, execute maximumProgram 2 s = some final ∧ Halted maximumProgram final ∧ final.pc = 3 ∧
      final.indices 1253 = max a b ∧ final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, i ≠ 1253 → final.indices i = s.indices i) := by
  by_cases h : a < b
  · let final : MachineState := {s with pc := 3,indices := Function.update s.indices 1253 b}
    refine ⟨final,?_,rfl,rfl,?_,rfl,rfl,?_⟩
    · simp [maximumProgram,execute,step,hpc,ha,hb,h,hz,final]
    · simp [final,Nat.max_eq_right h.le]
    · intro i hi;simp [final,hi]
  · let final : MachineState := {s with pc := 3,indices := Function.update s.indices 1253 a}
    refine ⟨final,?_,rfl,rfl,?_,rfl,rfl,?_⟩
    · simp [maximumProgram,execute,step,hpc,ha,hb,h,hz,final]
    · simp [final,Nat.max_eq_left (by omega : b ≤ a)]
    · intro i hi;simp [final,hi]

def layoutAssignments (q R : ℕ) : List Assignment := [
  .add 1254 64 1110,.add 1255 1051 1110,.mul 1256 1254 1254,.literal 1257 (arenaCoefficient q R),
  .mul 1263 1112 1256,.mul 1264 1257 1263,
  .literal 1265 6,.mul 1265 1265 1256,.add 1258 1253 1265,.add 1259 1258 1264,
  .literal 1265 3,.mul 1265 1265 1255,.add 1260 1259 1265,
  .literal 1265 4,.mul 1265 1265 1256,.add 1261 1253 1265,.add 1262 1258 1263]

def paddingArguments : List Assignment := [
  .add 1100 1250 1110,.add 1101 1254 1110,.add 1102 1251 1110,.add 1103 1253 1110]
def transposeArguments : List Assignment := [
  .add 0 1254 1110,.add 16 1253 1110,.add 17 1261 1110]
def gramArguments : List Assignment := [
  .add 1004 1254 1110,.add 1005 1261 1110,.add 1006 1253 1110,.add 1007 1258 1110]
def inverseArguments : List Assignment := [
  .add 1100 1254 1110,.add 1200 1258 1110,.add 1201 1259 1110,.literal 1202 0]
def recoveryArguments : List Assignment := [
  .literal 1110 0,
  .add 1004 1254 1110,.add 1005 1262 1110,.add 1006 1261 1110,.add 1007 1260 1110]
def cropArguments : List Assignment := [
  .add 0 1250 1110,.add 20 1254 1110,.add 16 1260 1110,.add 17 1252 1110]

/-- One finite root program. Its complete correctness/execution proof is in
UniformGramInverseRootWork and its caller/runtime proof is in
UniformGramInverseRuntimeWork. -/
def rootSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program initialAssignments,maximumProgram,NLAMatrixRadixPadding.paddingProgram 2,program (layoutAssignments q R),
  program paddingArguments,NLAIdentityPaddingProgram.paddingProgram,
  program transposeArguments,NLAMatrixConjugateTranspose.transposeProgram,
  program gramArguments,NLAUniformMatrixRoot.rootProgram scheme,
  program inverseArguments,NLAUniformPositiveInverseProgram.inverseProgram scheme,
  program recoveryArguments,NLAUniformMatrixRoot.rootProgram scheme,
  program cropArguments,NLAMatrixBlockGather.blockGatherProgram]

def rootProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (rootSources scheme) 0 (programSize (rootSources scheme))++[.halt]

end NLAUniformGramInverseRootProgram
