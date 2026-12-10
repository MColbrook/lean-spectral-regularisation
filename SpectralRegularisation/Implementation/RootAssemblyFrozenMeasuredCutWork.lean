module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenInstalledPacketWork
public import SpectralRegularisation.Implementation.RootAssemblyActualStageGrowthWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedMeasuredCutWork
public import SpectralRegularisation.Implementation.RootAssemblyFinalWork
public import SpectralRegularisation.Implementation.RootAssemblyTerminalOutputFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyFirstReturnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyGridOrigin NLARootAssemblyChildReceiver
  NLARootAssemblyPrivateReturn NLARootAssemblyFinal NLARootTerminalContinuation NLARootInstalledReturnAnalysis
  NLAIndividualReferenceSelector NLARootAssemblyProjectorSum
open NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators

/-- Nearest-neighbour and projector inequalities for exactly the frozen
unflagged eigenvalues of the installed corrected matrix. -/
theorem frozen_measured_cut {p:Parameters} {A:CMatrix p.n} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)} {s:MachineState}
    (I:FrozenInstalled p A scores flags s) (normA:‖A‖≤1) {m:ℕ} (e:Fin m ↪ Fin p.n) (kept:∀ i,e i∉flags):
    let v:=nodes p.n s ∘ e
    let σ:=fun i:Fin m=>NLASpectralBounds.nearestGap (nodes p.n s) (e i)
    1≤Q p ∧ (∀ i,‖v i‖≤2) ∧ (∀ i,0≤σ i) ∧ (∀ i,σ i≤4) ∧
      (∀ i k,i≠k → σ i≤dist (v i) (v k)) ∧ ∀ i,1≤Q p*σ i:=by
  intro v σ
  let B:=matrix p.n s 120001
  let X:=matrix p.n s 120002
  let W:=matrix p.n s 120003
  let z:=nodes p.n s
  have close:‖B-A‖<p.delta/3:=I.close
  have bounded:‖B‖≤2:=by
    have tri:=norm_add_le (B-A) A
    rw [sub_add_cancel] at tri
    linarith only [tri,close,normA,p.delta_half]
  have nb (i:Fin p.n):‖z i‖≤2:=by
    have rt:=(isRoot_of_diagonalization_iff B X W z I.inverse.2 I.diagonalization _).mpr ⟨i,rfl⟩
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ rt).trans bounded
  have gem (i:Fin m):=NLASpectralBounds.nearestGap_positive_attained_minimum z I.injective (e i)
    (NLASpectralBounds.fin_has_other_index p.order (e i))
  have hQ:1≤Q p:=by
    have rad:=radius_small p
    have rr:p.radius<1:=by norm_num at rad;linarith only [rad,p.delta_half]
    have pos:=p.radius_positive
    have n2:(2:ℝ)≤p.n:=by exact_mod_cast p.order
    unfold Q M
    rw [←mul_div_assoc]
    apply (le_div_iff₀ pos).mpr
    norm_num
    linarith
  refine ⟨hQ,fun i=>nb _,fun i=>(gem i).1.le,?_,?_,?_⟩
  · intro i
    obtain ⟨k,_,hit⟩:=(gem i).2.1
    change NLASpectralBounds.nearestGap z (e i)≤4
    rw [hit]
    exact (norm_sub_le _ _).trans (by linarith only [nb (e i),nb k])
  · intro i k ne
    rw [dist_eq_norm]
    exact (gem i).2.2 (e k) (e.injective.ne ne.symm)
  · intro i
    exact (one_le_basisProjector_norm X W I.inverse.2 (e i)).trans (I.cap (e i) (kept i))
end NLARootIndividualReference
end
