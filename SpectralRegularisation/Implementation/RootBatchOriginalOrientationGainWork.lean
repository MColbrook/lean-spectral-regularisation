module

public import SpectralRegularisation.Implementation.RootBatchAsymmetricSignConjugationWork
public import SpectralRegularisation.Implementation.RootBatchSignsFromAccurateRowsWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredScaledGainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
  NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

/-- Extend measured_scaled_gain to the actual selected-row layout. The right source is an ordinary column and the left source is an adjoint row. -/
theorem original_orientation_gain {r s : ℕ} (p : Parameters) (D : SourceData p.n r s) (E : CMatrix p.n)
    (z : Fin p.n→ℂ) (pick : Selected D z) (m : ℕ) (size : m=paperM p.n p.depth)
    (ids : Fin m→Fin p.n) (inj : Function.Injective ids) (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (score : Fin p.n→ℝ) (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (fast : accelerated p) (a : MachineState) (pc : a.pc=0)
    (dim : a.indices 177003=p.n) (cnt : a.indices 177004=m)
    (l : a.indices 177005=leftBase p.n m) (r : a.indices 177006=rightBase p.n m)
    (lp : a.indices 177001=a.indices 177002+leftBase p.n m) (rp : a.indices 177000=a.indices 177002+rightBase p.n m)
    (P Q : Fin m→ℝ) (pL : ∀ i,0<P i) (pR : ∀ i,0<Q i)
    (sL : ∀ i,P i≤4*‖trueRows D z pick ids i‖) (sR : ∀ i,Q i≤4*‖trueCols D z pick ids i‖)
    (lerr : ∀ i,‖panelVector p.n a true i-(((P i)⁻¹:ℝ):ℂ) • nodeRows D z pick ids i‖≤1/(10000*(p.n:ℝ)^4))
    (rerr : ∀ i,‖conjugateVector (panelVector p.n a false i)-(((Q i)⁻¹:ℝ):ℂ) • nodeCols D z pick ids i‖≤1/(10000*(p.n:ℝ)^4)) :
    ∃ (t : ℕ) (f : MachineState),execute selectedPanelSigns t a=some f ∧ Halted selectedPanelSigns f ∧
      t≤3400*p.n*m+8 ∧ (∀ x,x<a.indices 177002 → f.memory x=a.memory x) ∧
      GainBank p D.B E m f (rawBase m p.n (a.indices 177002)) (nomBase m p.n (a.indices 177002)) :=by
  let left:=panelVector (m:=m) p.n a true
  let right : Fin m→EuclideanSpace ℂ (Fin p.n):=fun i=>conjugateVector (panelVector p.n a false i)
  have hn : 1≤p.n:=by have:=p.order;omega
  have rn1 : (1:ℝ)≤p.n:=by exact_mod_cast hn
  have shrink : 1/(10000*(p.n:ℝ)^4)≤1/(10000*(p.n:ℝ)^2):=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rn1 (by decide : 2≤4)) (by norm_num))
  obtain ⟨ln,rn⟩:=true_entries_nonzero D z pick ids near
  have val (i : Fin m):=matched_vector_slack D (ids i) (z (ids i)) (near _) (pick.rr (ids i)) (pick.rc (ids i))
    (pick.lr (ids i)) (pick.lc (ids i)) (pick.rightMax (ids i)) (pick.leftMax (ids i))
  have lc:=reconstructed_scaled_phase left (nodeRows D z pick ids) (trueRows D z pick ids) P ln pL sL (fun i=>(lerr i).trans shrink)
    (fun i=>by dsimp only [nodeRows,trueRows];rw [row_sub,row_norm,row_norm];exact (val i).2)
  have rc:=reconstructed_scaled_phase right (nodeCols D z pick ids) (trueCols D z pick ids) Q rn pR sR (fun i=>(rerr i).trans shrink)
    (fun i=>by dsimp only [nodeCols,trueCols];rw [col_sub,col_norm,col_norm];exact (val i).1)
  have lpwr (i : Fin m) : 0<∑ j : Fin p.n,Complex.normSq (panelRow a true i j):=by
    simpa [signEnergy,observedSignCoefficients,List.sum_ofFn,left,panelVector,Complex.star_def] using scaled_energy_pos hn left _ P ln lc i
  have rpwr (i : Fin m) : 0<∑ j : Fin p.n,Complex.normSq (panelRow a false i j):=by
    simpa [signEnergy,observedSignCoefficients,List.sum_ofFn,right,panelVector,conjugateVector,Complex.star_def,Complex.normSq_conj] using scaled_energy_pos hn right _ Q rn rc i
  obtain ⟨k,t,logic,f,ex,h,ct,cr,early,_,sig⟩:=signs_from_selected_panels a pc m p.n (by rw [size];exact (paperM_bounds p).1) hn dim cnt l r lp rp lpwr rpwr
  have oneSide:=conjugated_left_direction_signs _ _ logic.memory sig
  have orientation : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) (fun j i=>star (left i j)) (fun j i=>star (right i j)) logic.memory k:=by
    simpa [left,right,conjugateVector,panelVector] using oneSide
  have s1:=rescaled_computed left right P Q logic.memory orientation
  have s2:=normalized_computed _ _ (trueRows D z pick ids) (trueCols D z pick ids) logic.memory s1
  obtain ⟨S,sz,un,vn,marks⟩:=approx_projector_set p D z pick ids inj near score flags upper _ _ lc rc logic.memory s2
  refine ⟨_,f,ex,h,ct,early,⟨measured_bank hn _ _ logic f cr sig,?_,?_,?_⟩⟩
  · simpa only [nomBase,Bool.false_eq_true,↓reduceIte,physical_direction cr] using un
  · simpa only [nomBase,↓reduceIte,physical_direction cr] using vn
  · intro u v du dv A c τ ph
    simp only [nomBase,Bool.false_eq_true,↓reduceIte,physical_direction cr] at du dv ph ⊢
    simpa only [size] using (gain_of_selected_marks p D E u v _ _ du dv fast S (by simpa only [←size] using sz)
      un vn marks A c τ ph).1
end NLARootBatch.Gather
end
