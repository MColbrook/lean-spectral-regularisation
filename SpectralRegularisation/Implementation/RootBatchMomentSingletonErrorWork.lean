module

public import SpectralRegularisation.Implementation.RootBatchMomentRectangularErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
/-- A singleton is a proof-only unit vector. The executable implementation
just reads one cached product coordinate and multiplies it by eight. -/
theorem singleton_taylor_moment_error {k w : ℕ} (target : Fin k)
    (coarse : Fin w→Fin k) (ci : Function.Injective coarse)
    (V : Fin k→ℂ) (G : Fin k→Fin k→ℂ) (R : Fin w→ℂ) (x : ℂ)
    (ε : ℝ) (ε0 : 0≤ε) (hv : ∀ i,‖V i‖≤2)
    (vZero : ∀ i,(∀ j,i≠coarse j) → V i=0)
    (eg : ∀ j,‖R j-G target (coarse j)‖≤2*ε)
    (hardware : ‖x-(∑ j,R j*V (coarse j))/8‖≤ε) :
    ‖(8:ℂ)*x-(∑ j,G target j*V j)‖≤128*(k:ℝ)^2*ε := by
  classical
  let unit : Fin k→ℂ:=fun i=>if i=target then 1 else 0
  have hu : ∀ i,‖unit i‖≤2 := by intro i;by_cases h:i=target <;>simp [unit,h]
  have uz : ∀ i,(∀ j:Fin 1,i≠target) → unit i=0 := by
    intro i missing
    simp [unit,missing 0]
  have original : (∑ i,∑ j,star (unit i)*G i j*V j)=∑ j,G target j*V j := by
    calc
      _ = ∑ i,if i=target then (∑ j,G target j*V j) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h:i=target <;>simp [unit,h]
      _ = _ := by simp
  have bound:=natural_rectangular_moment_error (fun _:Fin 1=>target) coarse
    (fun _ _ _=>Subsingleton.elim _ _) ci unit V (fun _=>1) (fun _=>x) G (fun _ j=>R j)
    ε ε0 hu hv uz vZero (by intro i;simp [unit]) (fun _ j=>eg j) (fun _=>hardware)
  simpa only [original,Finset.sum_range_one,star_one,one_mul] using bound
theorem singleton_diagonal_error {k : ℕ} (target : Fin k) (value exact : ℂ) (ε : ℝ) (ε0 : 0≤ε)
    (rounded : ‖value-exact‖≤2*ε) : ‖value-exact‖≤128*(k:ℝ)^2*ε := by
  have positive : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show 1≤k by have:=target.isLt;omega)
  have coefficient : (2:ℝ)≤128*(k:ℝ)^2 := by nlinarith
  exact rounded.trans (mul_le_mul_of_nonneg_right coefficient ε0)
#print axioms singleton_taylor_moment_error
#print axioms singleton_diagonal_error
end NLARootBatch.MomentConstruction
end
