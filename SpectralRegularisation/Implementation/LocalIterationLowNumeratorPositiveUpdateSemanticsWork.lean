module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPositiveUpdateExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorRowWordsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSDataWork

@[expose] public section

/-! The physical positive branch constructs an exact matrix-column
replacement, its actual squared flag and the matching updated coefficient.
The divisor is a produced positive real; no final low-register preservation
is inferred from the conjugation helper's narrower public frame. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPositiveUpdateSemantics
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorFactorization NLALocalIterationMixedMomentContraction
open NLALocalIterationLowNumeratorPrologMeaning NLALocalIterationLowNumeratorUpdateGeometry

theorem arrays {original initial final : MachineState} {j q : ℕ}
    (h : NLALocalIterationLowNumeratorPositiveUpdateExecution.Result original j q initial final)
    (hj : j < original.indices 1) :
    ∃ delta : ℝ,0 < delta ∧
      basis original final=Matrix.updateCol (basis original initial) ⟨j,hj⟩
        (fun i=>readComplex initial.memory
          (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) i.val/(delta:ℂ)) ∧
      flags original final ⟨j,hj⟩=columnSquare (basis original final) ⟨j,hj⟩ ∧
      ((64/81:ℝ) <= flags original final ⟨j,hj⟩ ∧ flags original final ⟨j,hj⟩ <= 1) ∧
      (∀ k : Fin (original.indices 1),k.val≠j → flags original final k=flags original initial k) ∧
      (∀ k : Fin (original.indices 1),readComplex final.memory
        (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val=
          if k.val=j then (delta:ℂ) else readComplex initial.memory
            (NLALocalIterationLowNumeratorLayout.projection (original.indices 0) (original.indices 1) (original.indices 31)) k.val) ∧
      coefficients original final=coefficients original initial := by
  let d:=original.indices 0
  let r:=original.indices 1
  let F:=original.indices 31
  let B:=basisStar d r F
  let H:=coefficientStar d r F
  let N:=NLALocalIterationLowNumeratorLayout.norms d r F
  let P:=NLALocalIterationLowNumeratorLayout.projection d r F
  let D:=NLALocalIterationLowNumeratorLayout.normalized d r F
  let T:=normalizedStar d r F
  let J : Fin r:=⟨j,hj⟩
  let E:=B+2*(j*d)
  rcases h.stages with ⟨n,hn,hc⟩
  let delta:=n.registers 70*n.registers 78
  let u : Fin d → ℂ:=fun i=>readComplex initial.memory
    (NLALocalIterationLowNumeratorLayout.residual d r F) i.val/(delta:ℂ)
  have hBN : B+2*r*d <= N := by
    dsimp [N,NLALocalIterationLowNumeratorLayout.norms,coefficientStar,B]
    ring_nf
    omega
  have hHN : H+2*r*r <= N := by
    dsimp [N,NLALocalIterationLowNumeratorLayout.norms,H]
    ring_nf <;> omega
  have hNP : N+r <= P:=projection_norm_gap d r F
  have hPD : P+2*r <= D:=projection_before_normalized d r F
  have hDT : D+2*d=T:=rfl
  have hRowH : E+2*d <= H:=by
    exact NLALocalIterationLowAdjointGeometry.row_end d r B j hj
  have hRowN : E+2*d <= N:=by omega
  have hPrefix : ∀ a,a < N → n.memory a=initial.memory a := by
    intro a ha
    exact hn.memory a (by change a < D ∨ D+2*d <= a;left;omega)
      (by change a≠N+j;omega) (by change a≠P+2*j;omega) (by change a≠P+2*j+1;omega)
  have hBasisBefore : basis original n=basis original initial := by
    funext i k
    have hEnd:=le_trans (NLAGeneralRectangularProductWords.left_end B r d k.val i.val k.isLt i.isLt) hBN
    have w:=NLAGeneralRectangularProductWords.read_prefix n.memory initial.memory N B (k.val*d+i.val) hPrefix hEnd
    exact congrArg star w
  have hVec : (fun i : Fin d=>readComplex n.memory D i.val)=u:=funext hn.words
  have hBasisUpdate : basis original final=Matrix.updateCol (basis original initial) J u := by
    have hw:=NLALocalIterationLowNumeratorRowWords.array_update B D T J n.memory final.memory hc.words hc.memory (by change B+2*r*d <= T;omega)
    change basis original final=Matrix.updateCol (basis original n) J (fun i=>readComplex n.memory D i.val) at hw
    rwa [hBasisBefore,hVec] at hw
  have hFlagCopy : ∀ k : Fin r,flags original final k=flags original n k := by
    intro k
    have hk : k.val < r:=k.isLt
    exact hc.memory (N+k.val) (by change N+k.val < T ∨ T+2*d <= N+k.val;left;omega)
      (by change N+k.val < E ∨ E+2*d <= N+k.val;right;omega)
  have hPCopy : ∀ k : Fin r,readComplex final.memory P k.val=readComplex n.memory P k.val := by
    intro k
    have hk : k.val < r:=k.isLt
    apply Complex.ext
    · exact hc.memory (P+2*k.val) (by change P+2*k.val < T ∨ T+2*d <= P+2*k.val;left;omega)
        (by change P+2*k.val < E ∨ E+2*d <= P+2*k.val;right;omega)
    · exact hc.memory (P+2*k.val+1) (by change P+2*k.val+1 < T ∨ T+2*d <= P+2*k.val+1;left;omega)
        (by change P+2*k.val+1 < E ∨ E+2*d <= P+2*k.val+1;right;omega)
  have hActual : flags original final J=columnSquare (basis original final) J := by
    calc
      flags original final J=flags original n J:=hFlagCopy J
      _=NLAVectorSquaredSumProgram.value d 1 D n.memory:=hn.flag_actual
      _=vectorSquare (fun i : Fin d=>readComplex n.memory D i.val):=value_complex d D n.memory
      _=vectorSquare u:=by rw [hVec]
      _=columnSquare (basis original final) J:=by rw [hBasisUpdate,updateCol_square_self]
  refine ⟨delta,hn.scale_positive,hBasisUpdate,hActual,?_,?_,?_,?_⟩
  · rw [hFlagCopy J]
    exact hn.flag_window
  · intro k hkj
    have hk : k.val < r:=k.isLt
    have hNk : N+k.val < P:=by omega
    exact (hFlagCopy k).trans (hn.memory (N+k.val)
      (by change N+k.val < D ∨ D+2*d <= N+k.val;left;omega)
      (by change N+k.val≠N+j;omega) (by change N+k.val≠P+2*j;omega) (by change N+k.val≠P+2*j+1;omega))
  · intro k
    exact (hPCopy k).trans (hn.projection_words k)
  · funext k l
    have hEnd:=le_trans (NLAGeneralRectangularProductWords.left_end H r r l.val k.val l.isLt k.isLt) hHN
    have hCopyWord : readComplex final.memory H (l.val*r+k.val)=readComplex n.memory H (l.val*r+k.val) := by
      apply Complex.ext
      · exact hc.memory _ (by change H+2*(l.val*r+k.val) < T ∨ T+2*d <= H+2*(l.val*r+k.val);left;omega)
          (by change H+2*(l.val*r+k.val) < E ∨ E+2*d <= H+2*(l.val*r+k.val);right;omega)
      · exact hc.memory _ (by change H+2*(l.val*r+k.val)+1 < T ∨ T+2*d <= H+2*(l.val*r+k.val)+1;left;omega)
          (by change H+2*(l.val*r+k.val)+1 < E ∨ E+2*d <= H+2*(l.val*r+k.val)+1;right;omega)
    have hOldWord:=NLAGeneralRectangularProductWords.read_prefix n.memory initial.memory N H (l.val*r+k.val) hPrefix hEnd
    exact congrArg star (hCopyWord.trans hOldWord)

end NLALocalIterationLowNumeratorPositiveUpdateSemantics
end
