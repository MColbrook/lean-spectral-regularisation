module

public import SpectralRegularisation.Implementation.RootBatchReconstructedGainBankWork
public import SpectralRegularisation.Implementation.RootBatchScaledMeasuredSignsWork

@[expose] public section

/-! Sign gain for actual scaled reconstructed row and column words at
matched nodes. The sign routine receives the observed words directly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
  NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

def nodeRows {n r s m : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z) (ids : Fin m→Fin n) :=
  fun i=>rowVec (sourceLeft D (z (ids i)) (pick.lr (ids i)))
def nodeCols {n r s m : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z) (ids : Fin m→Fin n) :=
  fun i=>colVec (sourceRight D (z (ids i)) (pick.rc (ids i)))

theorem scaled_energy_pos {n m : ℕ} (hn : 1≤n) (obs truth : Fin m→EuclideanSpace ℂ (Fin n)) (P : Fin m→ℝ)
    (nz : ∀ i,truth i≠0) (close : phaseAccurate (scaledFamily (rescaledRead obs P) truth) truth) (i : Fin m) :
    0<signEnergy (observedSignCoefficients obs) i := by
  have e:=measured_energy hn _ truth nz close i
  rw [observedSignEnergy_eq] at e ⊢
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro h
  simp [scaledFamily,rescaledRead,h] at e

theorem measured_scaled_gain {r s : ℕ} (p : Parameters) (D : SourceData p.n r s) (E : CMatrix p.n)
    (z : Fin p.n→ℂ) (pick : Selected D z) (m : ℕ) (size : m=paperM p.n p.depth)
    (ids : Fin m→Fin p.n) (inj : Function.Injective ids) (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (score : Fin p.n→ℝ) (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (fast : accelerated p) (L R base : ℕ) (a : MachineState) (pc : a.pc=0) (arena : a.indices 110900=base)
    (left right : Fin m→EuclideanSpace ℂ (Fin p.n)) (P Q : Fin m→ℝ)
    (pL : ∀ i,0<P i) (pR : ∀ i,0<Q i)
    (sL : ∀ i,P i≤4*‖trueRows D z pick ids i‖) (sR : ∀ i,Q i≤4*‖trueCols D z pick ids i‖)
    (lerr : ∀ i,‖left i-(((P i)⁻¹:ℝ):ℂ) • nodeRows D z pick ids i‖≤1/(10000*(p.n:ℝ)^2))
    (rerr : ∀ i,‖right i-(((Q i)⁻¹:ℝ):ℂ) • nodeCols D z pick ids i‖≤1/(10000*(p.n:ℝ)^2))
    (panel : ConventionalSignInputs true (fun _ : Fin m=>(1:ℝ))
      (fun i j=>star (left i j)) (fun i j=>star (right i j)) L R 0 (NLAMemoryBaseCompiler.logicalView base a)) :
    ∃ (t : ℕ) (f : MachineState),execute shiftedSignsCode t a=some f ∧ Halted shiftedSignsCode f ∧
      t≤3400*p.n*m ∧ (∀ x,x<base → f.memory x=a.memory x) ∧
      GainBank p D.B E m f (rawBase m p.n base) (nomBase m p.n base) := by
  have hn : 1≤p.n:=by have:=p.order;omega
  obtain ⟨ln,rn⟩:=true_entries_nonzero D z pick ids near
  have val (i : Fin m):=matched_vector_slack D (ids i) (z (ids i)) (near _) (pick.rr (ids i)) (pick.rc (ids i))
    (pick.lr (ids i)) (pick.lc (ids i)) (pick.rightMax (ids i)) (pick.leftMax (ids i))
  have lc:=reconstructed_scaled_phase left (nodeRows D z pick ids) (trueRows D z pick ids) P ln pL sL lerr
    (fun i=>by dsimp only [nodeRows,trueRows];rw [row_sub,row_norm,row_norm];exact (val i).2)
  have rc:=reconstructed_scaled_phase right (nodeCols D z pick ids) (trueCols D z pick ids) Q rn pR sR rerr
    (fun i=>by dsimp only [nodeCols,trueCols];rw [col_sub,col_norm,col_norm];exact (val i).1)
  obtain ⟨k,t,logic,f,ex,h,ct,rel,early,_,sig⟩:=physical_unit_signs (by rw [size];exact (paperM_bounds p).1)
    hn _ _ L R base a pc arena panel
    (fun i=>by simpa [signEnergy,observedSignCoefficients,List.sum_ofFn] using scaled_energy_pos hn left _ P ln lc i)
    (fun i=>by simpa [signEnergy,observedSignCoefficients,List.sum_ofFn] using scaled_energy_pos hn right _ Q rn rc i)
  have s1:=rescaled_computed left right P Q logic.memory sig
  have s2:=normalized_computed _ _ (trueRows D z pick ids) (trueCols D z pick ids) logic.memory s1
  obtain ⟨S,sz,un,vn,marks⟩:=approx_projector_set p D z pick ids inj near score flags upper _ _ lc rc logic.memory s2
  have cr : NLAMemoryBaseCompiler.CoreRel 110900 110901 base logic f:=⟨rel.registers,rel.indices,rel.base_value,rel.memory⟩
  refine ⟨_,f,ex,h,by nlinarith only [ct],early,⟨measured_bank hn _ _ logic f cr sig,?_,?_,?_⟩⟩
  · simpa only [nomBase,Bool.false_eq_true,↓reduceIte,physical_direction cr] using un
  · simpa only [nomBase,↓reduceIte,physical_direction cr] using vn
  · intro u v du dv A c τ ph
    simp only [nomBase,Bool.false_eq_true,↓reduceIte,physical_direction cr] at du dv ph ⊢
    simpa only [size] using (gain_of_selected_marks p D E u v _ _ du dv fast S (by simpa only [←size] using sz)
      un vn marks A c τ ph).1
end NLARootBatch.Gather
end
