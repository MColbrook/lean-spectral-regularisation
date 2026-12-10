module

public import SpectralRegularisation.Implementation.RootBatchReferenceWeightedGramCompletionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
open NLALocalIterationMixedMomentContraction
theorem measured_padded_quadratic {n d k r τ m v:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ) (z:ℂ)
    (P:ℝ) (n1:1≤n) (pos:0<P) (rr:r≤n)
    (pol:∀ i,‖x i‖≤2) (zr:‖z‖≤2) (sep:∀ i j:Fin d,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (ub:∀ i a,‖U i a‖≤2) (cb:∀ a,‖c a‖≤8*Real.sqrt n*(2:ℝ)^τ*P)
    (low:∀ i,‖lowCoordinate x U c z i‖≤(2:ℝ)^τ*P)
    (order:Fin m ≃ FeatureIndex (τ+14) r (taylorDepth τ n)) (R:Fin k→Fin d→ℂ) (embed:Fin m→Fin v)(inj:Function.Injective embed)
    (M:Fin v→Fin v→ℂ)(weights:Fin v→ℂ)
    (published:∀i,weights (embed i)=featureWeight x U c z (order i))
    (padding:∀b,(∀i,b≠embed i) → weights b=0)
    (entries:∀ j l,weights (embed j)≠0 → weights (embed l)≠0 → ‖M (embed j) (embed l)-gramMoment R (fun i f=>featureVector x U z (order f) i) j l‖≤
      128*(n:ℝ)^2*((2:ℝ)^(momentPrecision τ n))⁻¹):
    (∀ i f,‖featureVector x U z (order f) i‖≤2) ∧
    |(quadraticForm M weights).re -
      vectorSquare (fun t=>∑ i:Fin d,R t i*expandedCoordinate x U c z (τ+14) (taylorDepth τ n) i)|<P^2/1000:=by
  classical
  let a:=fun i:Fin m=>featureWeight x U c z (order i)
  let F:=fun (i:Fin d)(j:Fin m)=>featureVector x U z (order j) i
  let ε:=128*(n:ℝ)^2*((2:ℝ)^(momentPrecision τ n))⁻¹
  have act(i j:Fin m)(hi:a i≠0)(hj:a j≠0):‖M (embed i) (embed j)-gramMoment R F i j‖≤ε:=
    entries i j (fun h=>hi ((published i).symm.trans h)) (fun h=>hj ((published j).symm.trans h))
  obtain ⟨N,val,all⟩:=weighted_gram_completion (fun i j=>M (embed i) (embed j)) (gramMoment R F) a ε
    (by dsimp [ε];positivity) act
  obtain ⟨unit,approx⟩:=padded_moment_quadratic x U c z P n1 pos rr pol zr sep ub cb low order R N all
  have eq:quadraticForm M weights=quadraticForm N a:=by
    rw [quadratic_form_injected embed inj M weights padding, val]
    have same:(fun j=>weights (embed j))=a:=funext published
    rw [same]
  exact ⟨unit,by rw [eq];exact approx⟩
end NLARootBatch.MomentGeometry
end
