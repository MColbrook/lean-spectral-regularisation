module

public import SpectralRegularisation.Implementation.RootBatchReferenceGridLogWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGlobalMomentBudgetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCountedGroupsWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def tauExponent (n:ℕ):ℕ:=Nat.clog (2^192) (n^23)
def spatialCutoff (n:ℕ):ℕ:=2^(tauExponent n)

theorem spatial_cutoff_minimal (n k:ℕ):
    n^23≤(spatialCutoff n)^192 ∧ (n^23≤(2^k:ℕ)^192 → spatialCutoff n≤2^k):=by
  have swap(j:ℕ):((2:ℕ)^j)^192=(2^192)^j:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have big:1<(2:ℕ)^192:=by decide
  constructor
  · unfold spatialCutoff;rw [swap];exact Nat.le_pow_clog big (n^23)
  · intro smaller
    rw [swap] at smaller
    have small:= (Nat.clog_le_iff_le_pow big).2 smaller
    exact Nat.pow_le_pow_right (by decide) small

theorem tau_exponent_cost (n:ℕ):tauExponent n≤Nat.clog 2 (2*n):=by
  let k:=Nat.clog 2 (2*n)
  have bound:n≤2^k:=by have fromLog:=Nat.le_pow_clog (by decide : 1<2) (2*n);dsimp [k];omega
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2^192)).2
  calc
    n^23≤(2^k)^23:=Nat.pow_le_pow_left bound _
    _≤(2^k)^192:=Nat.pow_le_pow_right (by positivity) (by decide)
    _=(2^192)^k:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]

def tauInputs:List Assignment:=[
  .mul 190386 180000 180000,.mul 190387 190386 190386,.mul 190388 190387 190387,
  .mul 190389 190388 190388,.mul 190380 190389 190387,.mul 190380 190380 190386,
  .mul 190380 190380 180000,.literal 190381 (2^192)]
def binarySizeInputs:List Assignment:=[
  .literal 190386 0,.add 185151 190384 190386,.add 190377 190382 190386,
  .add 190380 180000 180000,.literal 190381 2]
def saveMomentParameters:List Assignment:=[
  .literal 190386 0,.add 190378 190382 190386,.add 190380 185151 190378,.literal 190386 64,
  .add 186203 190380 190386,.literal 190386 4096,.mul 186203 186203 190386,.literal 190386 20,
  .add 190379 190380 190386,.literal 190386 128,.mul 190379 190379 190386,
  .literal 190386 14,.add 190302 185151 190386]

theorem start_tau_inputs (a:MachineState) (n:ℕ) (dim:a.indices 180000=n):
    let s:=run tauInputs a
    s.indices 190380=n^23 ∧ s.indices 190381=2^192 ∧ s.indices 180000=n ∧
    s.memory=a.memory ∧ s.registers=a.registers ∧
    ∀ k,k<190380 ∨ 190389<k → s.indices k=a.indices k:=by
  intro s;refine ⟨?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [s,tauInputs,run,applyAssignment,value,destination,dim];ring
  · simp [s,tauInputs,run,applyAssignment,value,destination]
  · simpa [s,tauInputs,run,applyAssignment,value,destination] using dim
  · intro k out;apply run_index_outside;intro b mem eq
    have inList: k∈tauInputs.map destination:=List.mem_map.mpr ⟨b,mem,eq.symm⟩
    simp [tauInputs,destination] at inList;omega

theorem binary_size_inputs (a:MachineState) (n:ℕ) (dim:a.indices 180000=n)
    (t:a.indices 190384=spatialCutoff n) (e:a.indices 190382=tauExponent n):
    let s:=run binarySizeInputs a
    s.indices 185151=spatialCutoff n ∧ s.indices 190377=tauExponent n ∧
    s.indices 190380=2*n ∧ s.indices 190381=2 ∧ s.memory=a.memory ∧ s.registers=a.registers ∧
    ∀ k,k∉[185151,190377,190380,190381,190386] → s.indices k=a.indices k:=by
  intro s;refine ⟨?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [s,binarySizeInputs,run,applyAssignment,value,destination,t]
  · simp [s,binarySizeInputs,run,applyAssignment,value,destination,e]
  · simp [s,binarySizeInputs,run,applyAssignment,value,destination,dim,two_mul]
  · simp [s,binarySizeInputs,run,applyAssignment,value,destination]
  · intro k out;apply run_index_outside;intro b mem eq
    have hit:k∈binarySizeInputs.map destination:=List.mem_map.mpr ⟨b,mem,eq.symm⟩
    simp [binarySizeInputs,destination] at hit;simp at out;omega

theorem installed_moment_parameters (a:MachineState) (n:ℕ) (g:a.indices 190382=Nat.clog 2 (2*n))
    (t:a.indices 185151=spatialCutoff n):
    let s:=run saveMomentParameters a
    s.indices 186203=momentPrecision (spatialCutoff n) n ∧
    s.indices 190379=taylorDepth (spatialCutoff n) n ∧ s.indices 190302=spatialCutoff n+14 ∧
    s.indices 190378=Nat.clog 2 (2*n) ∧ s.indices 185151=spatialCutoff n ∧
    s.memory=a.memory ∧ s.registers=a.registers ∧
    ∀ k,k∉[186203,190302,190378,190379,190380,190386] → s.indices k=a.indices k:=by
  intro s;refine ⟨?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [s,saveMomentParameters,run,applyAssignment,value,destination,g,t,momentPrecision,Nat.mul_comm]
  · simp [s,saveMomentParameters,run,applyAssignment,value,destination,g,t,taylorDepth,Nat.mul_comm]
  · simp [s,saveMomentParameters,run,applyAssignment,value,destination,g,t]
  · simp [s,saveMomentParameters,run,applyAssignment,value,destination,g]
  · simpa [s,saveMomentParameters,run,applyAssignment,value,destination] using t
  · intro k out;apply run_index_outside;intro b mem eq
    have hits:k∈saveMomentParameters.map destination:=List.mem_map.mpr ⟨b,mem,eq.symm⟩
    simp [saveMomentParameters,destination] at hits;simp at out;omega
end NLARootBatch.MomentGeometry
end
