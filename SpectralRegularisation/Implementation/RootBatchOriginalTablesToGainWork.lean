module

public import SpectralRegularisation.Implementation.RootBatchOriginalCoordinateOrientationWork
public import SpectralRegularisation.Implementation.RootBatchBothFrozenPanelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
  NLAMatrixVectorNormBridge NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator
def originalTableSigns:=sequenceProgram bothSelectedScans selectedPanelSigns
/-- Starting from the two original occupied-group directories, reconstruct
every selected right column and left adjoint row and obtain the actual
signed correction gain. All inputs refer to the single original state. -/
theorem original_tables_to_gain {r s : ℕ} (p : Parameters) (D : SourceData p.n r s) (E : CMatrix p.n)
    (z : Fin p.n→ℂ) (pick : Selected D z) (m : ℕ) (size : m=paperM p.n p.depth)
    (ids : Fin m→Fin p.n) (inj : Function.Injective ids) (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (score : Fin p.n→ℝ) (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (fast : accelerated p) (a : MachineState) (pc : a.pc=0)
    (l : a.indices 177005=leftBase p.n m) (r : a.indices 177006=rightBase p.n m)
    (lp : a.indices 177001=a.indices 177002+leftBase p.n m) (rp : a.indices 177000=a.indices 177002+rightBase p.n m)
    (P Q : Fin m→ℝ) (pL : ∀ i,0<P i) (pR : ∀ i,0<Q i)
    (sL : ∀ i,P i≤4*‖trueRows D z pick ids i‖) (sR : ∀ i,Q i≤4*‖trueCols D z pick ids i‖)
    (L R : ℕ→PaperRow p.n)
    (LB : FrozenSelectedPanel a true L m) (RB : FrozenSelectedPanel a false R m)
    (ols : ∀ i : Fin m,LeftSourceRow (L i.val) D (z (ids i)) (pick.lr (ids i)) (P i))
    (ors : ∀ i : Fin m,RightSourceRow (R i.val) D (z (ids i)) (pick.rc (ids i)) (Q i))
    (zero : a.indices 143010=0) (one : a.indices 176997=1)
    (source : a.indices (selectedPanel true)=a.indices (sourcePort true 177018))
    (sorted : panelOffset (a.indices (directionPanel true)) p.n m≤a.indices (directionPanel false))
    (arena : a.indices 177011≤a.indices 177002) :
    ∃ t f,execute originalTableSigns t a=some f ∧ Halted originalTableSigns f ∧
      t≤rowCostPrefix L (a.indices (sourcePort true 177016)) m+rowCostPrefix R (a.indices (sourcePort false 177016)) m+3400*p.n*m+16 ∧
      (∀ x,x<a.indices 177011 → f.memory x=a.memory x) ∧
      GainBank p D.B E m f (rawBase m p.n (a.indices 177002)) (nomBase m p.n (a.indices 177002)):=by
  obtain ⟨u,b,scans,hs,uc,lrows,rrows,md,kept⟩:=both_frozen_panels a pc L R p.order LB RB zero one source sorted
  let c:={b with pc:=0}
  have ix (k : ℕ) (h : selectedPersistent k=true) (ne : k≠143010) : c.indices k=a.indices k:=md k h ne
  have lerr (i : Fin m) : ‖panelVector p.n c true i-(((P i)⁻¹:ℝ):ℂ) • nodeRows D z pick ids i‖≤1/(10000*(p.n:ℝ)^4):=by
    have eq:= (ols i).oriented
    change ‖panelVector p.n b true i-(((P i)⁻¹:ℝ):ℂ) • rowVec (sourceLeft D (z (ids i)) (pick.lr (ids i)))‖≤_
    rw [←eq];exact lrows i
  have rerr (i : Fin m) : ‖conjugateVector (panelVector p.n c false i)-(((Q i)⁻¹:ℝ):ℂ) • nodeCols D z pick ids i‖≤1/(10000*(p.n:ℝ)^4):=by
    have eq:=(ors i).oriented
    change ‖conjugateVector (panelVector p.n b false i)-(((Q i)⁻¹:ℝ):ℂ) • colVec (sourceRight D (z (ids i)) (pick.rc (ids i)))‖≤_
    rw [←eq,conjugate_vector_distance];exact rrows i
  have base:=ix 177002 (by decide) (by decide)
  obtain ⟨t,f,signs,hh,ct,early,gain⟩:=original_orientation_gain p D E z pick m size ids inj near score flags upper fast c rfl
    ((ix _ (by decide) (by decide)).trans LB.dim) ((ix _ (by decide) (by decide)).trans LB.total)
    ((ix _ (by decide) (by decide)).trans l) ((ix _ (by decide) (by decide)).trans r)
    (by rw [ix 177001 (by decide) (by decide),base,lp]) (by rw [ix 177000 (by decide) (by decide),base,rp])
    P Q pL pR sL sR lerr rerr
  rw [base] at early gain
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ scans hs signs,halted_sequence _ _ _ hh,by omega,
    fun x hx=>(early x (hx.trans_le arena)).trans (kept x hx),⟨⟨gain.signs.dim,gain.signs.digits⟩,gain.left,gain.right,gain.gain⟩⟩
end NLARootBatch.Gather
end
