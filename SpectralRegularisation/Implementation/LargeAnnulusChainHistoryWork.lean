module

public import SpectralRegularisation.Implementation.LargeAnnulusContractionExecutionWork

@[expose] public section

/-! Finite ghost histories extracted from actual disk results. These are
postconditions, never supplied runtime tables or assumptions of execution.
Universal factor-occurrence bounds retain multiplicity and allow each
query's internal root order to differ. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainHistory
open Polynomial DeterministicSpectralRegularisation NLALargeAnnulusIteration
  NLALargeAnnulusContractionExecution NLAThreeShellCentreMachine
open scoped BigOperators

def DiskData (m B : ℕ) (p : ℂ[X]) (c d : ℂ) (r : ℝ) : Prop:=
  0<r ∧ r≤5 ∧ ‖d‖≤3 ∧ r/2≤‖d-c‖ ∧ ‖d-c‖≤2*r ∧
    (∀ a : Fin m→ℂ,p=∏ i,(X-C (a i)) →
      22*m≤25*Nat.card {i : Fin m // ‖a i-d‖≤r/100} ∧
      NLARootSplitNumerics.derivativeOrder m<Nat.card {i : Fin m // ‖a i-d‖≤r/100}) ∧
    (∀ a : Fin m→ℂ,p=∏ i,(X-C (a i)) → ∀ R : ℝ,0<R →
      22*m≤25*Nat.card {i : Fin m // ‖a i-c‖≤R} → r/100≤R/50) ∧
    (∀ a : Fin m→ℂ,p=∏ i,(X-C (a i)) → ∀ R : ℝ,
      22*m≤25*Nat.card {i : Fin m // ‖a i-c‖≤R/100} →
      R≤50*NLARootRadiusEndpoints.threshold B → False)

def Produced (m B : ℕ) (p : ℂ[X]) (k : ℕ) (c d : ℂ) (R : ℝ) : Prop:=
  ∃ centres : ℕ→ℂ, ∃ radii : ℕ→ℝ, centres 0=c ∧ centres k=d ∧
    R=radii (k-1)/100 ∧ ∀ j,j<k → DiskData m B p (centres j) (centres (j+1)) (radii j)

theorem disk_data_of_actual {m B : ℕ} {p : ℂ[X]} {c : ℂ} {final : MachineState}
    (hDisk : Disk m p c final) (hForce : ForcedProgress m B p c final)
    (hContract : Contractive m p c final) :
    ∃ r : ℝ,final.registers 12=r/100 ∧ DiskData m B p c (outputCentre final) r := by
  obtain ⟨hZero,r,hPos,hFive,hR,hY,hLo,hHi,hMass⟩:=hDisk
  refine ⟨r,hR,hPos,hFive,hY,hLo,hHi,hMass,?_,?_⟩
  · intro a ha R hRpos hCaptured
    have h:=hContract a ha R hRpos hCaptured hZero
    simpa only [hR] using h
  · intro a ha R hCaptured hSmall
    exact (hForce a ha R hCaptured hSmall) hZero

theorem produced_single {m B : ℕ} {p : ℂ[X]} {c d : ℂ} {r R : ℝ}
    (hR : R=r/100) (hData : DiskData m B p c d r) : Produced m B p 1 c d R := by
  refine ⟨fun j=>if j=0 then c else d,fun _=>r,by simp,by simp,?_,?_⟩
  · simpa only [Nat.sub_self] using hR
  · intro j hj
    have hz : j=0:=by omega
    subst j
    simpa only [ite_true,show (0+1=0)=False by decide,ite_false] using hData

theorem produced_cons {m B k : ℕ} (hk : 0<k) {p : ℂ[X]} {c d e : ℂ} {r R : ℝ}
    (hData : DiskData m B p c d r) (hTail : Produced m B p k d e R) :
    Produced m B p (k+1) c e R := by
  obtain ⟨cs,rs,hStart,hEnd,hRadius,hSteps⟩:=hTail
  have hk0 : k≠0 := Nat.ne_of_gt hk
  refine ⟨fun j=>if j=0 then c else cs (j-1),fun j=>if j=0 then r else rs (j-1),
    by simp,?_,?_,?_⟩
  · simpa only [Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,Nat.add_sub_cancel] using hEnd
  · simpa only [Nat.add_sub_cancel,if_neg hk0] using hRadius
  · intro j hj
    cases j with
    | zero => simpa only [ite_true,show (0+1=0)=False by decide,ite_false,Nat.add_sub_cancel,hStart] using hData
    | succ j =>
      have h:=hSteps j (by omega)
      simpa only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.succ_eq_add_one,
        Nat.add_eq_zero_iff,one_ne_zero,and_false,Nat.add_sub_cancel] using h

end NLALargeAnnulusChainHistory
end
