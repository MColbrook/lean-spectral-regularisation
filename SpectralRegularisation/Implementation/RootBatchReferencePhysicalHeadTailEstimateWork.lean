module

public import SpectralRegularisation.Implementation.RootBatchReferenceTailOperatorAndSplitWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTrueLowCoordinatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootMixedQR NLALocalIterationMixedMomentContraction
  NLARootBatch.MomentEmbed NLARootBatch.ExactHead NLALocalIterationMixedMomentExecutionData NLAResolventVectorAccuracy
open scoped Matrix.Norms.L2Operator BigOperators
theorem physical_head_tail_estimate {n d r τ m:ℕ}(R Y:CMatrix n)(hd:d≤n)(t:Fin n)(P:ℝ)(pos:0<P)
    (x:Fin (n-d)→ℂ)(U:Fin (n-d)→Fin r→ℂ)(c:Fin r→ℂ)(z:ℂ)(side:Bool)(a:MachineState)
    (ltCoord:∀i,lowCoordinate x U c z i=Y (lowSortedIndex d i) t)
    (budget:∀i,‖lowCoordinate x U c z i‖≤(2:ℝ)^τ*P)
    (tri:∀i j:Fin n,(j.val < i.val) → R i j=0)(cols:∀j,∑i:Fin n,‖R i j‖^2≤16)
    (qr:|‖columnMap R (WithLp.toLp 2 (fun i=>Y i t))‖-P|≤P/10000)
    (head:a.memory (a.indices (headPort side)+t.val)=headSquares n d R Y hd t)
    (quad:let tail:=subTail d R;let b:=a.indices (187530+planeOffset side)+2*(t.val*m)
          let g:=a.indices (187531+planeOffset side)+2*(t.val*(m*m))
          |(quadraticForm (tailBankMatrix (v:=m) a.memory g) (tailBankWeights a.memory b)).re-
            vectorSquare (fun l=>∑j,tail l j*expandedCoordinate x U c z (τ+14) (taylorDepth τ n) j)|<P^2/1000):
    squaredNormEstimate (headAndTail side m t.val a) P:=by
  let tail:=subTail d R
  let y:Fin (n-d)→ℂ:=lowCoordinate x U c z
  let v:Fin (n-d)→ℂ:=expandedCoordinate x U c z (τ+14) (taylorDepth τ n)
  let H:=headSquares n d R Y hd t
  let K:=‖columnMap R (WithLp.toLp 2 (fun i=>Y i t))‖
  let S:=‖columnMap tail (WithLp.toLp 2 y)‖
  let E:=‖columnMap tail (WithLp.toLp 2 v)‖
  let Q:=(rowForm m (a.indices (187530+planeOffset side)) (a.indices (187531+planeOffset side)) t.val a.memory).re
  have split:K^2=H+S^2:=by
    have eq:y=fun i=>Y (lowSortedIndex d i) t:=funext ltCoord
    dsimp only [S];rw [eq];exact exact_head_tail_norm_square R Y hd tri t
  have expense:|S-E|≤P/1000:=(abs_norm_sub_norm_le _ _).trans
    (transformed_expansion_error_four (n:=n) (T:=τ+14) x U c z P pos (Nat.sub_le _ _) budget (columnMap tail) (tail_operator_bound R hd cols)).le
  have err:|Q-E^2|≤P^2/1000:=by
    dsimp only [Q,E];rw [target_major_row_form,column_map_square];exact quad.le
  have h0:0≤H:=by unfold H headSquares;exact Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _)
  have final:=measured_head_and_tail_scalar H S E K P Q h0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) pos.le split qr expense err
  unfold headAndTail
  rw [head];exact final
end NLARootBatch.MomentGeometry
end
