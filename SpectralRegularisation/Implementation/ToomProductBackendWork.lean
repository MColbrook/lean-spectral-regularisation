module

/- A uniform fixed-program multiplication backend for ordinary complex arrays.
   Its radix is fixed at construction; arbitrary runtime counts are supported. -/
public import SpectralRegularisation.Implementation.ToomRootExecutionWork
public import SpectralRegularisation.Implementation.NewtonStepMachineWork

@[expose] public section

noncomputable section
namespace NLAToomProductBackend
open DeterministicSpectralRegularisation NLAToomRootProgram NLAToomRootExecution
open NLAFixedArityToom NLAToomDFSLevel

theorem productBackend (k : ℕ) (hk : 2 ≤ k) :
    NLANewtonStepMachine.ProductBackend (rootProgram k) (scratchWords k) (rootClock k) := by
  have hLength : 0 < (rootProgram k).length := by rw [rootProgram_length];omega
  refine ⟨hLength,?_⟩
  intro before after stop count a b out p q s hCount hp hq hSeparateA hSeparateB
    hpc h0 h1 h15 h16 h17 h18 hP hQ
  let source : MachineState := {s with pc := 0}
  obtain ⟨steps,result,he,hh,hpResult,hw,hm,hi,hr,ht⟩ :=
    root_execution k count a b out hk hCount p q hp hq hSeparateA hSeparateB
      source rfl h0 h15 h16 h17 h18 hP hQ
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (rootProgram k) after stop steps source result he
  rw [hStart] at hTrace
  have hFetch := embedProgram_halt_target before (rootProgram k) after stop result hh
  refine ⟨steps,relocateState before.length result,hTrace,hFetch,?_,hw,hm,hi,hr,ht⟩
  change before.length+result.pc = before.length+(rootProgram k).length-1
  omega

def rootConstant (k : ℕ) : ℕ := 29*(nodeOverhead k*k+1)+175

theorem rootClock_le_leaf_count (k count : ℕ) (hk : 2 ≤ k) :
    rootClock k count ≤ rootConstant k*(2*k-1)^(Nat.clog k count) := by
  let level := Nat.clog k count
  let N := paddedCount k count
  have hNpos : 1 ≤ N := by
    have h := pow_pos (by omega : 0 < k) level
    exact h
  have hCountN : count ≤ N := count_le_paddedCount k count hk
  have hLevelN : level ≤ N := NLAToomRadixCapacity.level_le_size k level hk
  have hNLeaf : N ≤ (2*k-1)^level := Nat.pow_le_pow_left (by omega) level
  have hSub := subtreeClock_le_leaf_count k level hk
  have hLinear : 38*N+3*level+24*count+110 ≤ 175*N := by omega
  dsimp only [rootClock,rootConstant]
  change subtreeClock k level+38*N+3*level+24*count+110 ≤
    (29*(nodeOverhead k*k+1)+175)*(2*k-1)^level
  calc
    _ ≤ 29*(nodeOverhead k*k+1)*(2*k-1)^level+175*N := by omega
    _ ≤ 29*(nodeOverhead k*k+1)*(2*k-1)^level+175*(2*k-1)^level := by omega
    _ = _ := by ring

/-- Fixed `M` gives an actual arbitrary-count RAM multiplication clock with
    exponent at most `1+1/M`, stated using integer powers. -/
theorem fixed_radix_rootClock_power_bound (M count : ℕ) (hM : 0 < M) (hCount : 0 < count) :
    (rootClock (2^M) count)^M ≤
      (rootConstant (2^M)*(2^M)^2)^M*count^(M+1) := by
  let k : ℕ := 2^M
  let level := Nat.clog k count
  have hK : 2 ≤ k := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ M by omega)
    simpa only [pow_one] using h
  have hClock := rootClock_le_leaf_count k count hK
  have hLeaf := fixed_radix_leaf_power_bound M level
  have hN : k^level ≤ k*count := by
    have h : paddedCount k count < k*count := by
      simpa only [Nat.max_eq_right (by omega : 1 ≤ count)] using paddedCount_lt_radix_mul k count hK
    exact h.le
  have hExponent : M+1 ≤ 2*M := by omega
  have hKPower : k^(M+1) ≤ (k^2)^M := by
    rw [show (k^2)^M = k^(2*M) from (pow_mul k 2 M).symm]
    exact Nat.pow_le_pow_right (by omega : 1 ≤ k) (by omega)
  calc
    _ ≤ (rootConstant k*(2*k-1)^level)^M := Nat.pow_le_pow_left hClock M
    _ = (rootConstant k)^M*((2*k-1)^level)^M := by rw [mul_pow]
    _ ≤ (rootConstant k)^M*(k^level)^(M+1) := Nat.mul_le_mul_left _ hLeaf
    _ ≤ (rootConstant k)^M*(k*count)^(M+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
    _ = (rootConstant k)^M*k^(M+1)*count^(M+1) := by rw [mul_pow];ring
    _ ≤ (rootConstant k)^M*(k^2)^M*count^(M+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKPower)
    _ = _ := by rw [mul_pow]

end NLAToomProductBackend
