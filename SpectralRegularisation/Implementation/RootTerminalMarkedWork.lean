module

public import SpectralRegularisation.Implementation.RootTerminalTargetDirectionWork
public import SpectralRegularisation.Implementation.RootFirstIndividualGainWindowWork

@[expose] public section

/-! A terminal dispatch at the actual first selector has a genuine
threshold violation. The target uses that label, rather than the
maximal-weight label, which need not witness this threshold. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalDirection
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootLiteralFirstSelection NLAIndividualCoordinateAdjustment NLADegreeOneStationaryCount
open scoped Matrix.Norms.L2Operator BigOperators

theorem flag_three {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s)
    (flag : s.indices 120190=3) :
    n<1048576 ∧ ∃ i : Fin n, (Qterm p)^2 < NLARootFirstIndividualGain.scoreWord s i ∧
      Qterm p < ‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes n s) i := by
  classical
  have hf:=h.flag
  rw [flag] at hf
  have small : n<1048576 := by
    by_contra nope
    rw [ite_eq_right nope] at hf
    split_ifs at hf <;> omega
  rw [ite_eq_left small] at hf
  have bad : NLAIndividualReferenceSelector.badCount s≠0 := by intro e;simp [e] at hf
  let violations := (List.range (s.indices 0)).filter
    (fun k=>decide ((s.registers 114001)^2<NLAIndividualReferenceSelector.score s k))
  have nonempty : violations≠[] := by
    intro e
    apply bad
    change violations.length=0
    rw [e,List.length_nil]
  obtain ⟨k,hk⟩:=List.exists_mem_of_ne_nil violations nonempty
  have member:=List.mem_filter.mp hk
  have kn : k<n:=h.reference.dimension ▸ List.mem_range.mp member.1
  let i : Fin n:=⟨k,kn⟩
  have raw : (s.registers 114001)^2<NLAIndividualReferenceSelector.score s i :=
    of_decide_eq_true member.2
  rw [h.threshold,ite_eq_left small] at raw
  have hn : 2≤n:=h.parameter_n ▸ p.order
  have spec:=NLARootFirstIndividualGain.stored_score_identity h hn i
  have gp := (NLASpectralBounds.nearestGap_positive_attained_minimum _ h.reference.injective i
    (NLASpectralBounds.fin_has_other_index hn i)).1
  rw [spec.2.2] at raw
  refine ⟨small,i,spec.2.1 ▸ raw,?_⟩
  exact (sq_lt_sq₀ (div_nonneg (by norm_num) p.radius_positive.le) (div_nonneg (norm_nonneg _) gp.le)).mp raw

def terminalPencil {n : ℕ} (B X W : CMatrix n) (l : Fin n→ℂ)
    (xw : X*W=1) (wx : W*X=1) (diag : B=X*diagonal l*W) (inj : Function.Injective l)
    (i : Fin n) (cw cx : ℝ) : SimpleMatrixPencil n where
  B:=B
  X:=X
  W:=W
  eigenvals:=l
  hXW:=xw
  hWX:=wx
  hB:=diag
  hSimple:=inj
  u:=adjustedColumn X W (nominal (W i) cw)
  v:=fun j=>star (adjustedRow X W (nominal (fun q=>X q i) cx) j)

/-- The terminal direction itself supplies all marked-index, norm, and
spectral-avoidance hypotheses, for any reference covered by the paper. -/
theorem marked_and_avoids (p : Parameters) (B X W : CMatrix p.n) (l : Fin p.n→ℂ)
    (xw : X*W=1) (wx : W*X=1) (diag : B=X*diagonal l*W) (inj : Function.Injective l)
    (i : Fin p.n) (cw cx : ℝ)
    (hw : length (W i) ≤ cw) (hw' : cw ≤ (101/100)*length (W i))
    (hx : length (fun j=>X j i) ≤ cx) (hx' : cx ≤ (101/100)*length (fun j=>X j i))
    (violation : Qterm p < ‖basisProjector X W i‖/NLASpectralBounds.nearestGap l i) :
    let D:=terminalPencil B X W l xw wx diag inj i cw cx
    ‖euclidean D.u‖ ≤ 1 ∧ ‖euclidean D.v‖ ≤ 1 ∧
    4*NLASpectralBounds.nearestGap l i < (p.radius/16)*‖projectorOverlap (basisProjector X W i) D.u D.v‖ ∧
    (∀ (t : ℂ), t≠0 → ∀ j, ¬(B+t • outerProduct D.u D.v).charpoly.IsRoot (l j)) := by
  let a:=adjustedColumn X W (nominal (W i) cw)
  let b:=adjustedRow X W (nominal (fun q=>X q i) cx)
  let D:=terminalPencil B X W l xw wx diag inj i cw cx
  have cert:=targeted (by have:=p.order;omega : 1≤p.n) X W xw wx i cw cx hw hw' hx hx'
  have bright : ‖euclidean (fun j=>star (b j))‖=‖euclidean b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq,euclidean,norm_star]
  have ov : projectorOverlap (basisProjector X W i) D.u D.v=rowOverlap (basisProjector X W i) a b := by
    simp [projectorOverlap,rowOverlap,D,terminalPencil,a,b]
  have gp := (NLASpectralBounds.nearestGap_positive_attained_minimum l inj i
    (NLASpectralBounds.fin_has_other_index p.order i)).1
  have hr:=p.radius_positive
  have scale : (4096:ℝ)*NLASpectralBounds.nearestGap l i < p.radius*‖basisProjector X W i‖ := by
    rw [Qterm] at violation
    have vv:=(div_lt_div_iff₀ hr gp).mp violation
    norm_num at vv
    linarith
  refine ⟨cert.1,bright ▸ cert.2.1,?_,?_⟩
  · rw [ov]
    have upper := mul_le_mul_of_nonneg_left cert.2.2.2.2.2 hr.le
    change p.radius*(‖basisProjector X W i‖/8)≤p.radius*‖rowOverlap (basisProjector X W i) a b‖ at upper
    linarith
  · intro t ht j
    change ¬(B+t • outerProduct a (fun k=>star (b k))).charpoly.IsRoot (l j)
    rw [←NLARootFirstIndividualUpdate.adjusted_outer]
    exact NLARootFirstIndividualUpdate.avoids_old_values B X W l a b wx xw diag inj
      (fun j=>(cert.2.2.1 j).1) (fun j=>(cert.2.2.1 j).2) t ht j
/-- Gain before and after the correction for the very same adjusted pair.
The two correction hypotheses are precisely the separately checked
acceptance conditions in the change-of-reference procedure. -/
theorem terminal_phase_gain (p : Parameters) (hTerminal : ¬accelerated p)
    (B E X W : CMatrix p.n) (l : Fin p.n→ℂ)
    (xw : X*W=1) (wx : W*X=1) (diag : B=X*diagonal l*W) (inj : Function.Injective l)
    (i : Fin p.n) (cw cx : ℝ)
    (hw : length (W i) ≤ cw) (hw' : cw ≤ (101/100)*length (W i))
    (hx : length (fun j=>X j i) ≤ cx) (hx' : cx ≤ (101/100)*length (fun j=>X j i))
    (violation : Qterm p < ‖basisProjector X W i‖/NLASpectralBounds.nearestGap l i)
    (A : ℕ) (c z : ℂ) (C : CMatrix p.n) :
    let D:=terminalPencil B X W l xw wx diag inj i cw cx
    let F:=outerProduct D.u D.v
    let y:=phasePoint p ⟨B,E⟩ F F z
    PhaseChoice p ⟨B,E⟩ F F A c z →
    frob C≤eta p → (9/10:ℝ)*‖y.B.charpoly.discr‖≤‖(corrected y C).B.charpoly.discr‖ →
    potential p y≥potential p ⟨B,E⟩+1 ∧ potential p (corrected y C)≥potential p ⟨B,E⟩+1 := by
  intro D F y phase correction retention
  have marked:=marked_and_avoids p B X W l xw wx diag inj i cw cx hw hw' hx hx' violation
  exact NLARootLocalStagePotential.terminal_gain p hTerminal D E i A c z C
    marked.1 marked.2.1 marked.2.2.1 phase correction retention

end NLARootTerminalDirection
end
