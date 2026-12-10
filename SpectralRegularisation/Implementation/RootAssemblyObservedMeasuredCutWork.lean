module

public import SpectralRegularisation.Implementation.RootAssemblyCurrentMatrixViewWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentRetainedReferenceWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentGapWordsWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentParameterFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyParentMeasuredCutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalContinuation NLARootAssemblyGridOrigin NLARootLiteralFirstSelection NLARootAssemblyFirstStop
open scoped Matrix.Norms.L2Operator
/-- Intrinsic bounds read at the current cutoff, using the actual measured gaps of the corrected reference. -/
theorem current_measured_cut {p:Parameters} {A base:CMatrix p.n} {j scanTime m:ℕ} {b r s:MachineState}
    (h:RoundObservation p A base j b r s) (scan:execute secondSelector scanTime {b with pc:=0}=some s)
    (halt:Halted secondSelector s) (acc:accelerated p) (flag:s.indices 114016=0)
    (e:Fin m ↪ Fin p.n) (eligible:∀ i,scoreWord s (e i)≤(s.registers 114001)^2):
    let q:=max 1 (s.registers 114001)
    let σ:=fun i:Fin m=>Real.sqrt (gapWord s (e i))
    let v:=nodes p.n s ∘ e
    1≤q ∧ (∀ i,σ i=NLASpectralBounds.nearestGap (nodes p.n s) (e i)) ∧
    (∀ i,‖v i‖≤2) ∧ (∀ i,0≤σ i) ∧ (∀ i,σ i≤4) ∧
    (∀ i k,i≠k → σ i≤dist (v i) (v k)) ∧ ∀ i,1≤q*σ i :=by
  intro q σ v
  obtain ⟨_,_,_,_,_,_,inv,_,simple,cap⟩:=current_retained_reference h acc flag
  obtain ⟨_,_,_,_,_,_,_,V⟩:=current_assembly_matrix h
  obtain ⟨_,_,_,_,read⟩:=read_after_selector h.frame h.live
  have bounds:=NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ h.left_inverse h.diagonalization h.ledger.norm
  have nb (i:Fin p.n):‖nodes p.n s i‖≤2:=by rw [V,read];exact bounds i
  have inj:Function.Injective (nodes p.n s):=V ▸ simple
  have entry (i:Fin m):=NLASpectralBounds.nearestGap_positive_attained_minimum (nodes p.n s) inj (e i) (NLASpectralBounds.fin_has_other_index p.order (e i))
  have word (i:Fin m):σ i=NLASpectralBounds.nearestGap (nodes p.n s) (e i):=by
    change Real.sqrt (gapWord s (e i))=_
    have g:gapWord s (e i)=(NLASpectralBounds.nearestGap (nodes p.n s) (e i))^2:=rescan_gap_words h scan halt (e i)
    rw [g,Real.sqrt_sq (entry i).1.le]
  refine ⟨le_max_left _ _,word,fun i=>nb _,fun i=>by rw [word];exact (entry i).1.le,?_,?_,?_⟩
  · intro i
    obtain ⟨k,_,hit⟩:=(entry i).2.1
    rw [word,hit]
    exact (norm_sub_le _ _).trans (by linarith only [nb (e i),nb k])
  · intro i k ne
    rw [word,dist_eq_norm]
    exact (entry i).2.2 (e k) (e.injective.ne ne.symm)
  · intro i
    have low:=one_le_basisProjector_norm (physicalX p.n s) (physicalW p.n s) inv (e i)
    have bound:=cap (e i) (eligible i)
    have tol:=low.trans bound
    rw [←V] at tol
    rw [word]
    exact tol.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (entry i).1.le)

theorem current_stored_budgets {p:Parameters} {A base:CMatrix p.n} {j scanTime:ℕ} {b r s:MachineState}
    (h:RoundObservation p A base j b r s) (ctl:RoundControls p b)
    (scan:execute secondSelector scanTime {b with pc:=0}=some s) (acc:accelerated p) (flag:s.indices 114016=0):
    64*(p.n:ℝ)≤p.delta*(2:ℝ)^(s.indices 91010) ∧ s.indices 91010+17≤3*s.indices 91010 ∧ 1≤s.registers 114001 :=by
  obtain ⟨_,lev⟩:=rescan_parameter_words ctl scan
  rw [lev]
  have hd:=p.delta_positive
  have hu:=p.delta_half
  have cover:=p.level_cover
  have cov:64*(p.n:ℝ)≤p.delta*(2:ℝ)^p.L:=by simpa only [mul_comm p.delta] using (div_le_iff₀ hd).mp cover
  have nr:(2:ℝ)≤p.n:=by exact_mod_cast p.order
  have range:9≤p.L:=by
    by_contra! small
    have low:(2:ℝ)^p.L≤2^8:=pow_le_pow_right₀ (by norm_num) (by omega)
    have upper:=mul_le_mul_of_nonneg_left low hd.le
    norm_num at upper
    linarith
  have rad:=radius_small p
  have rr:p.radius<1:=by norm_num at rad;linarith
  have pos:=p.radius_positive
  obtain ⟨_,cutoff,_⟩:=current_retained_reference h acc flag
  refine ⟨cov,by omega,?_⟩
  rw [cutoff]
  unfold NLARootLocalStagePotential.Q M
  rw [←mul_div_assoc]
  apply (le_div_iff₀ pos).mpr
  norm_num
  linarith
end NLARootIndividualReference
end
