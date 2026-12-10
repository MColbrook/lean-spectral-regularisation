module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSBodyExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSSpansWork

@[expose] public section

/-! Complete original-arena and unrelated metadata frames for the actual
GS body. Every write span is derived from its fixed concrete allocation;
the residual guard changes only REAL82 and PC before its chosen branch. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSFrames
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorFactorization
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorGSSpans
open NLALocalIterationLowNumeratorGSGuardData

theorem positive_frame {original initial final : MachineState} {j q : ℕ}
    (h : NLALocalIterationLowNumeratorPositiveUpdateExecution.Result original j q initial final)
    (hj : j < original.indices 1) :
    (∀ a,a < original.indices 31 ∨ factorEnd original <= a → final.memory a=initial.memory a) ∧
    (∀ i,Outside i → final.indices i=initial.indices i) ∧
    (∀ i,83 <= i → final.registers i=initial.registers i) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let N:=NLALocalIterationLowNumeratorLayout.norms d r F
  let P:=NLALocalIterationLowNumeratorLayout.projection d r F
  let D:=NLALocalIterationLowNumeratorLayout.normalized d r F
  let T:=normalizedStar d r F
  let B:=basisStar d r F
  have hN : Within original N r:=block_within original _ _ (by simp [blocks,N,d,r,F])
  have hP : Within original P (2*r):=block_within original _ _ (by simp [blocks,P,d,r,F])
  have hD : Within original D (2*d):=block_within original _ _ (by simp [blocks,D,d,r,F])
  have hT : Within original T (2*d):=block_within original _ _ (by simp [blocks,T,d,r,F])
  have hB : Within original B (2*r*d):=block_within original _ _ (by simp [blocks,B,d,r,F])
  have hRow : Within original (B+2*(j*d)) (2*d):=within_row hB hj
  rcases h.stages with ⟨n,hn,hc⟩
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact (hc.memory a (outside_span hT ha) (outside_span hRow ha)).trans
      (hn.memory a (outside_span hD ha) (outside_point hN ha hj)
        (outside_point hP ha (by have h : j < r:=hj;omega))
        (by simpa only [Nat.add_assoc] using outside_point (i:=2*j+1) hP ha (by have h : j < r:=hj;omega)))
  · intro i hi
    exact (hc.indices i hi).trans (hn.indices i hi)
  · intro i hi
    exact (hc.registers i hi).trans (hn.registers i hi)

theorem chosen_frame {original projected chosen : MachineState} {j q : ℕ}
    (h : Chosen original j q (zeroReady projected) chosen) (hj : j < original.indices 1) :
    (∀ a,a < original.indices 31 ∨ factorEnd original <= a → chosen.memory a=projected.memory a) ∧
    (∀ i,Outside i → chosen.indices i=projected.indices i) ∧
    (∀ i,83 <= i → chosen.registers i=projected.registers i) := by
  rcases h with ⟨hz,rfl⟩|hp
  · refine ⟨fun _ _=>rfl,fun _ _=>rfl,?_⟩
    intro i hi
    simp [zeroReady,show i≠82 by omega]
  · obtain ⟨hm,hi,hr⟩:=positive_frame hp hj
    refine ⟨hm,hi,?_⟩
    intro i hge
    exact (hr i hge).trans (by simp [zeroReady,show i≠82 by omega])

theorem body_frame {original initial final : MachineState} {j q : ℕ}
    (h : NLALocalIterationLowNumeratorGSBodyExecution.Result original j q initial final)
    (hj : j < original.indices 1) :
    (∀ a,a < original.indices 31 ∨ factorEnd original <= a → final.memory a=initial.memory a) ∧
    (∀ i,Outside i → final.indices i=initial.indices i) ∧
    (∀ i,83 <= i → final.registers i=initial.registers i) := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let X:=NLALocalIterationLowNumeratorLayout.input d r F
  let R:=NLALocalIterationLowNumeratorLayout.residual d r F
  let T:=coefficientTempStar d r F
  let H:=coefficientStar d r F
  have hX : Within original X (2*d):=block_within original _ _ (by simp [blocks,X,d,r,F])
  have hR : Within original R (2*d):=block_within original _ _ (by simp [blocks,R,d,r,F])
  have hT : Within original T (2*r):=block_within original _ _ (by simp [blocks,T,d,r,F])
  have hH : Within original H (2*r*r):=block_within original _ _ (by simp [blocks,H,d,r,F])
  have hRow : Within original (H+2*(j*r)) (2*r):=within_row hH hj
  rcases h.stages with ⟨p,b,hp,hb,hc⟩
  obtain ⟨hBM,hBI,hBR⟩:=chosen_frame hb hj
  refine ⟨?_,?_,?_⟩
  · intro a ha
    have hOutside : a < X ∨ R+2*d <= a:=by unfold Within at hX hR;omega
    exact (hc.memory a (outside_span hT ha) (outside_span hRow ha)).trans
      ((hBM a ha).trans (hp.memory a hOutside))
  · intro i hi
    exact (hc.indices i hi).trans ((hBI i hi).trans (hp.indices i hi))
  · intro i hi
    exact (hc.registers i hi).trans ((hBR i hi).trans (hp.registers i hi))

end NLALocalIterationLowNumeratorGSFrames
end
