module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSOutcomeDataWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSStateWork

@[expose] public section

/-! Exact preservation of every reviewed GS field by either finite
outcome and the actual counted-loop increment. Orthogonality and span
are proved from the previously produced invariant, not arbitrary-U data. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSStep
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorGSOutcomeData
open NLALocalIterationLowNumeratorGSState NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorFactorization

theorem step {original initial final : MachineState} {e : ℕ}
    (hOld : Invariant original e initial) (he : e < original.indices 1)
    (hCore : Core original e 0 final) (hOut : Outcome original initial final ⟨e,he⟩)
    (hMemory : ∀ a,a < original.indices 31 ∨ factorEnd original <= a → final.memory a=initial.memory a)
    (hIndices : ∀ i,Outside i → final.indices i=initial.indices i)
    (hRegisters : ∀ i,83 <= i → final.registers i=initial.registers i) (pc : ℕ) :
    Invariant original (e+1) (countedLoopBump final 119016 119094 pc) := by
  let J : Fin (original.indices 1):=⟨e,he⟩
  let U:=basis original initial
  let H:=coefficients original initial
  let x:=sourceVector original J
  let a:=projectedCoefficients original initial J
  let bumped:=countedLoopBump final 119016 119094 pc
  obtain ⟨hUB,hHB,hFB⟩:=arrays_of_memory original bumped final rfl
  have hCB : Core original (e+1) 0 bumped:=core_bump hCore pc
  have hMem : ∀ a,a < original.indices 31 ∨ factorEnd original <= a → bumped.memory a=original.memory a :=
    fun a ha=>(hMemory a ha).trans (hOld.memory a ha)
  have hIdx : ∀ i,Outside i → bumped.indices i=original.indices i := by
    intro i hi
    have hh : i≠119016:=by unfold Outside at hi;omega
    have hb : bumped.indices i=final.indices i:=by simp only [bumped,countedLoopBump,Function.update_of_ne hh]
    exact hb.trans ((hIndices i hi).trans (hOld.indices i hi))
  have hReg : ∀ i,83 <= i → bumped.registers i=original.registers i :=
    fun i hi=>(hRegisters i hi).trans (hOld.registers i hi)
  have hJZero : ∀ i,U i J=0:=hOld.future_basis J (by change e <= e;omega)
  have hFutureAlpha (k : Fin (original.indices 1)) (hk : e <= k.val) : a k=0 :=
    projection_zero_of_column_zero U x k (hOld.future_basis k hk)
  have hx : x∈columnSpace (sourceMatrix original) := by
    unfold x sourceVector columnSpace
    exact Submodule.subset_span ⟨J,rfl⟩
  rcases hOut with hz|⟨delta,hp⟩
  · refine ⟨hCB,Nat.succ_le_of_lt he,?_,?_,?_,?_,?_,?_,?_,?_,hMem,hIdx,hReg⟩
    · rw [hUB,hz.basis_same]
      exact hOld.orthogonal
    · rw [hUB,hz.basis_same]
      exact hOld.column_span
    · rw [hFB,hUB,hz.flags_same,hz.basis_same]
      exact hOld.flags_actual
    · rw [hFB,hz.flags_same]
      exact hOld.flags_window
    · intro k hk i
      rw [hUB,hz.basis_same]
      exact hOld.future_basis k (by omega) i
    · intro l hl k
      have hLJ : l≠J:=by intro hh;subst l;change e+1 <= e at hl;omega
      rw [hHB,hz.coefficient_update]
      change Function.update (H k) J (a k) l=0
      rw [Function.update_of_ne hLJ]
      exact hOld.future_coefficients l (by omega) k
    · intro l hl k hk
      rw [hHB,hz.coefficient_update]
      by_cases hLJ : l=J
      · subst l
        change Function.update (H k) J (a k) J=0
        rw [Function.update_self]
        exact hFutureAlpha k (by omega)
      · have hval : l.val≠e:=fun hh=>hLJ (Fin.ext hh)
        change Function.update (H k) J (a k) l=0
        rw [Function.update_of_ne hLJ]
        exact hOld.past_future_coefficients l (by omega) k (by omega)
    · intro l hl
      rw [hUB,hHB,hz.basis_same,hz.coefficient_update]
      by_cases hLJ : l=J
      · subst l
        have hc : (fun k=>Matrix.updateCol H J a k J)=a:=by funext k;simp [Matrix.updateCol]
        change x=matApply U (fun k=>Matrix.updateCol H J a k J)
        rw [hc]
        exact (zeroResidual_reconstruct U x hz.residual_zero).symm
      · have hval : l.val≠e:=fun hh=>hLJ (Fin.ext hh)
        have hc : (fun k=>Matrix.updateCol H J a k l)=(fun k=>H k l):=by funext k;simp [Matrix.updateCol,hLJ]
        rw [hc]
        exact hOld.reconstruction l (by omega)
  · let v:=normalizedVector original initial J delta
    have hDne : (delta:ℂ)≠0 := by
      intro hh
      have hr : delta=0:=by simpa using congrArg Complex.re hh
      have hpos:=hp.positive
      linarith
    have hRight (k : Fin (original.indices 1)) : vectorPairing (fun i=>U i k) v=0 :=
      normalizedResidual_pairing U hOld.orthogonal x (delta:ℂ) k
    have hvSpan : v∈columnSpace (sourceMatrix original) :=
      normalizedResidual_mem_span U (columnSpace (sourceMatrix original)) hOld.column_span x hx (delta:ℂ)
    refine ⟨hCB,Nat.succ_le_of_lt he,?_,?_,?_,?_,?_,?_,?_,?_,hMem,hIdx,hReg⟩
    · rw [hUB,hp.basis_update]
      exact updateCol_orthogonal U J v hOld.orthogonal hRight
    · rw [hUB,hp.basis_update]
      exact updateCol_mem_span U J v (columnSpace (sourceMatrix original)) hOld.column_span hvSpan
    · intro k
      rw [hFB,hUB]
      by_cases hk : k=J
      · subst k
        exact hp.flag_actual
      · calc
          flags original final k=flags original initial k:=hp.other_flags k hk
          _=columnSquare U k:=hOld.flags_actual k
          _=columnSquare (basis original final) k:=by
            rw [hp.basis_update,updateCol_square_other U J k v hk]
    · intro k
      rw [hFB]
      by_cases hk : k=J
      · subst k
        exact Or.inr hp.flag_window
      · rw [hp.other_flags k hk]
        exact hOld.flags_window k
    · intro k hk i
      have hKJ : k≠J:=by intro hh;subst k;change e+1 <= e at hk;omega
      rw [hUB,hp.basis_update]
      change Function.update (U i) J (v i) k=0
      rw [Function.update_of_ne hKJ]
      exact hOld.future_basis k (by omega) i
    · intro l hl k
      have hLJ : l≠J:=by intro hh;subst l;change e+1 <= e at hl;omega
      rw [hHB,hp.coefficient_update]
      change Function.update (H k) J (Function.update a J (delta:ℂ) k) l=0
      rw [Function.update_of_ne hLJ]
      exact hOld.future_coefficients l (by omega) k
    · intro l hl k hk
      have hKJ : k≠J:=by intro hh;subst k;change e+1 <= e at hk;omega
      rw [hHB,hp.coefficient_update]
      by_cases hLJ : l=J
      · subst l
        change Function.update (H k) J (Function.update a J (delta:ℂ) k) J=0
        rw [Function.update_self,Function.update_of_ne hKJ]
        exact hFutureAlpha k (by omega)
      · have hval : l.val≠e:=fun hh=>hLJ (Fin.ext hh)
        change Function.update (H k) J (Function.update a J (delta:ℂ) k) l=0
        rw [Function.update_of_ne hLJ]
        exact hOld.past_future_coefficients l (by omega) k (by omega)
    · intro l hl
      rw [hUB,hHB,hp.basis_update,hp.coefficient_update]
      by_cases hLJ : l=J
      · subst l
        have hc : (fun k=>Matrix.updateCol H J (Function.update a J (delta:ℂ)) k J)=Function.update a J (delta:ℂ):=by
          funext k;simp [Matrix.updateCol]
        change x=matApply (Matrix.updateCol U J v) (fun k=>Matrix.updateCol H J (Function.update a J (delta:ℂ)) k J)
        rw [hc]
        exact (normalizedResidual_reconstruct U J hJZero x (delta:ℂ) hDne).symm
      · have hval : l.val≠e:=fun hh=>hLJ (Fin.ext hh)
        have hc : (fun k=>Matrix.updateCol H J (Function.update a J (delta:ℂ)) k l)=(fun k=>H k l):=by
          funext k;simp [Matrix.updateCol,hLJ]
        rw [hc]
        have hz : H J l=0:=hOld.past_future_coefficients l (by omega) J (by change e <= e;omega)
        rw [matApply_updateCol_preserves U J v (fun k=>H k l) hz]
        exact hOld.reconstruction l (by omega)

end NLALocalIterationLowNumeratorGSStep
end
