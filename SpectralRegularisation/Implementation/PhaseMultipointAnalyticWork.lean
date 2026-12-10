module

public import SpectralRegularisation.Implementation.PhaseMultipointArgmaxWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointAnalytic
open NLAPhaseMultipointProgram

theorem degree_bound (N : ℕ) (p : Polynomial ℂ) (hp : p.degree<(N:WithBot ℕ)) :
    p.natDegree≤N-1 := by
  by_cases hz : p=0
  · simp [hz]
  · by_contra h
    have hn : N≤p.natDegree := by omega
    have hc : p.coeff p.natDegree=0 := (Polynomial.degree_lt_iff_coeff_zero p N).mp hp p.natDegree hn
    have hl : p.leadingCoeff=0 := by simpa only [Polynomial.coeff_natDegree] using hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hl

theorem selected_contract (N : ℕ) (hN : 0<N) (p : Polynomial ℂ)
    (hp : p.degree<(N:WithBot ℕ)) (radius : ℝ) (hRadius : 0<radius)
    (j : ℕ) (hj : j<sampleCount N)
    (hMax : ∀ i : ℕ, i<sampleCount N →
      ‖p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i)‖≤
      ‖p.eval (NLACayleyGridMachine.flatSample (mesh N) radius j)‖) :
    ‖NLACayleyGridMachine.flatSample (mesh N) radius j‖=radius ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖p.eval z‖) '' Metric.sphere 0 radius)≤
        ‖p.eval (NLACayleyGridMachine.flatSample (mesh N) radius j)‖ := by
  have hMesh : NLAOrdinaryPhaseMachine.mesh (N-1)=mesh N := by
    simp only [NLAOrdinaryPhaseMachine.mesh,mesh,Nat.sub_add_cancel (by omega : 1≤N)]
  have hCount : NLAOrdinaryPhaseMachine.sampleCount (N-1)=sampleCount N := by
    simp only [NLAOrdinaryPhaseMachine.sampleCount,sampleCount,hMesh]
  have h:=NLAOrdinaryPhaseMachine.selected_grid_contract p (N-1) (degree_bound N p hp)
    radius hRadius j (by simpa only [hCount] using hj)
    (by simpa only [hCount,hMesh] using hMax)
  simpa only [hMesh] using h

end NLAPhaseMultipointAnalytic
