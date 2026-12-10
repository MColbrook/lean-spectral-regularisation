module

public import SpectralRegularisation.Implementation.LargeAnnulusChainHistoryWork
public import SpectralRegularisation.Implementation.FiniteAnnulusProducedChainWork

@[expose] public section

/-! Physical terminal geometry of a finite history produced by execution.
The root factorization below is a ghost consequence of ordinary monicity
and degree, reused from the accepted Solution theorem. It is not runtime
input, and every history hypothesis is restricted to its produced prefix. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainGeometryExecution
open Polynomial DeterministicSpectralRegularisation NLALargeAnnulusChainHistory
  NLAThreeShellCentreMachine NLARootRadiusEndpoints
open scoped BigOperators

def TerminalDisk (m B : ℕ) (p : ℂ[X]) (c : ℂ) (final : MachineState) : Prop:=
  final.indices 3=0 ∧ final.indices 30030=0 ∧
    ∃ r0 : ℝ,0<r0 ∧ r0≤5 ∧ 50*threshold B<r0 ∧
      r0/3<‖outputCentre final-c‖ ∧ 0<final.registers 12 ∧
      ((m+3 : ℕ):ℝ)*final.registers 12≤r0/100 ∧ ‖outputCentre final‖≤3 ∧
      ∀ a : Fin m→ℂ,p=∏ i,(X-C (a i)) →
        22*m≤25*Nat.card {i : Fin m // ‖a i-outputCentre final‖≤final.registers 12} ∧
        NLARootSplitNumerics.derivativeOrder m<
          Nat.card {i : Fin m // ‖a i-outputCentre final‖≤final.registers 12}

theorem produced_terminal_geometry {m B : ℕ} (p : ℂ[X]) (hMonic : p.Monic)
    (hDegree : p.natDegree=m) (c : ℂ) (final : MachineState)
    (hTag : final.indices 3=0) (hCount : final.indices 30030=0)
    (hProduced : Produced m B p (2+Nat.clog 2 (100*(m+3))) c
      (outputCentre final) (final.registers 12)) : TerminalDisk m B p c final := by
  obtain ⟨cs,rs,hStart,hEnd,hRadius,hData⟩:=hProduced
  obtain ⟨a,ha⟩:=NLARootConfiguration.exists_monic_root_factorization p hMonic hDegree
  let J:=2+Nat.clog 2 (100*(m+3))
  have hJ : 0<J:=by dsimp [J];omega
  have hLast : J-1+1=J:=by omega
  have hEndJ : cs J=outputCentre final:=hEnd
  have hRadiusJ : final.registers 12=rs (J-1)/100:=hRadius
  have hPos : ∀ j,j<J → 0<rs j:=fun j hj=>(hData j hj).1
  have hBounds : ∀ j,j<J → rs j/2≤‖cs (j+1)-cs j‖ ∧ ‖cs (j+1)-cs j‖≤2*rs j :=
    fun j hj=>⟨(hData j hj).2.2.2.1,(hData j hj).2.2.2.2.1⟩
  have hMass : ∀ j,j<J → 22*m≤25*Nat.card {i : Fin m // ‖a i-cs (j+1)‖≤rs j/100} :=
    fun j hj=>((hData j hj).2.2.2.2.2.1 a ha).1
  have hContract : ∀ j,j<J → ∀ R : ℝ,0<R →
      22*m≤25*Nat.card {i : Fin m // ‖a i-cs j‖≤R} → rs j/100≤R/50 :=
    fun j hj=>(hData j hj).2.2.2.2.2.2.1 a ha
  have hProgress : ∀ j,j<J → ∀ R : ℝ,
      22*m≤25*Nat.card {i : Fin m // ‖a i-cs j‖≤R/100} →
      R≤50*threshold B → (0:ℕ)≠0 := by
    intro j hj R hCaptured hSmall
    exact False.elim ((hData j hj).2.2.2.2.2.2.2 a ha R hCaptured hSmall)
  have hGeometry:=NLAFiniteAnnulusProducedChain.source_terminal_parameters (m+3) m (by omega)
    a cs rs (fun _=>0) (threshold B) hPos hBounds hMass hContract hProgress (fun _ _=>rfl)
  have hFirst:=hData 0 (by omega : 0<J)
  have hTerminal:=hData (J-1) (by omega)
  have hMove : rs 0/3<‖outputCentre final-c‖ := by
    simpa only [hEnd,hStart] using hGeometry.2.2.1
  have hPositive : 0<final.registers 12 := by
    rw [hRadius]
    exact div_pos hTerminal.1 (by norm_num)
  have hScale : ((m+3 : ℕ):ℝ)*final.registers 12≤rs 0/100 := by
    rw [hRadius]
    exact hGeometry.2.2.2
  have hNorm : ‖outputCentre final‖≤3 := by
    have h:=hTerminal.2.2.1
    rw [hLast,hEnd] at h
    exact h
  refine ⟨hTag,hCount,rs 0,hFirst.1,hFirst.2.1,hGeometry.1,hMove,hPositive,hScale,hNorm,?_⟩
  intro b hb
  have h:=hTerminal.2.2.2.2.2.1 b hb
  simpa only [hLast,hEndJ,←hRadiusJ] using h

end NLALargeAnnulusChainGeometryExecution
end
