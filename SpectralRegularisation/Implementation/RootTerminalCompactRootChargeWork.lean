module

public import SpectralRegularisation.Implementation.RootTerminalCompactClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open DeterministicSpectralRegularisation NLARootIndividualReference
open scoped BigOperators

theorem finite_majorant (f : ℕ→ℝ) (N : ℕ) : ∃ K : ℝ,0<K ∧ ∀ n,n<N → f n≤K := by
  let S:=∑ n∈Finset.range N,|f n|
  refine ⟨S+1,by dsimp only [S];positivity,?_⟩
  intro n hn
  have bound : |f n|≤S:=Finset.single_le_sum (f:=fun i=>|f i|) (fun _ _=>abs_nonneg _) (Finset.mem_range.mpr hn)
  linarith only [bound,le_abs_self (f n)]

def rootFixed (n : ℕ) : ℝ :=
  (NLAFFTClientReferencePencilLog.interpolationBound n 1:ℝ)+(NLARootCirclePreparationExecution.preparationClock 2 n:ℝ)
    +11*(n:ℝ)+77+64+17

def rootVariable (n : ℕ) : ℝ := NLARootRecursionLogBudget.rootCoefficient*NLARootRecursionPositiveMass.weight n

def rootCoefficient (n F : ℕ) : ℝ := abs (rootFixed n)+abs (rootVariable n)*((2*33^12*rootScale n F:ℕ):ℝ)

theorem compact_root_charge {n L front : ℕ} (F : ℕ) (level : 1≤L) (limit : front≤F*L^8) :
    rootCharge n L front≤rootCoefficient n F*(L:ℝ)^8 := by
  let bits:=2*NLALocalIterationRootPrecisionProgram.requestedBits n L
  let arena:=NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))
  let ll:=(NLARootRecursionLogSize.inputLog n bits arena:ℝ)^12
  have h : ll≤((2*33^12*rootScale n F:ℕ):ℝ)*(L:ℝ)^8:=by
    dsimp only [ll,arena,bits]
    exact_mod_cast root_input_linear (n:=n) F level limit
  have z : 0≤ll:=by positivity
  have o : (1:ℝ)≤(L:ℝ)^8:=by exact_mod_cast (one_le_pow₀ level : 1≤L^8)
  have pay : rootVariable n*ll≤abs (rootVariable n)*(((2*33^12*rootScale n F:ℕ):ℝ)*(L:ℝ)^8):=
    mul_le_mul (le_abs_self _) h z (abs_nonneg _)
  have fixed : rootFixed n≤abs (rootFixed n)*(L:ℝ)^8:=(le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) o)
  have eq : rootCharge n L front=rootFixed n+rootVariable n*ll:=by
    simp only [rootCharge,rootFixed,rootVariable,bits,arena,ll];ring
  rw [eq]
  calc
    _ ≤ abs (rootFixed n)*(L:ℝ)^8+abs (rootVariable n)*(((2*33^12*rootScale n F:ℕ):ℝ)*(L:ℝ)^8) := add_le_add fixed pay
    _ = _ := by unfold rootCoefficient;ring

theorem uniform_compact_root_charge (F : ℕ→ℕ) :
    ∃ K : ℝ,0<K ∧ ∀ n L front,n<1048576 → 1≤L → front≤F n*L^8 → rootCharge n L front≤K*(L:ℝ)^8 := by
  obtain ⟨K,pos,ub⟩:=finite_majorant (fun n=>rootCoefficient n (F n)) 1048576
  exact ⟨K,pos,fun n L front small level limit=>(compact_root_charge (F n) level limit).trans
    (mul_le_mul_of_nonneg_right (ub _ small) (by positivity))⟩
#print axioms compact_root_charge
#print axioms uniform_compact_root_charge
end NLARootTerminalClock
end

