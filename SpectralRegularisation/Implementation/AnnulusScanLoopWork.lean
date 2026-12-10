module

/- Whole-loop termination, exact root count and charged linear runtime.
   The induction fuel is proof-only; the actual program compares the cursor to m. -/
public import SpectralRegularisation.Implementation.AnnulusScanCompletionWork

@[expose] public section

noncomputable section
namespace NLAAnnulusScanLoop
open DeterministicSpectralRegularisation NLAAnnulusScanMachine NLAAnnulusScanLogic
  NLAAnnulusScanRepresentation NLAAnnulusScanCompletion NLAAnnulusInterval
  NLARootRadiusNumerics

theorem scan_loop (fuel m left right i j : ℕ) (hm : 2 ≤ m) (eta : ℝ) (he : 0<eta)
    (L U : Fin m → ℝ) (hMono : Monotone L)
    (hWidth : ∀ t, U t ≤ (1+relativeRadiusError m)*eta ∨ U t ≤ (1+4*relativeRadiusError m)*L t)
    (s : MachineState) (h : LoopRep m left right i j eta s)
    (hi : i ≤ m) (hj : j ≤ i) (hFuel : m ≤ i+fuel)
    (hLWords : ∀ t : Fin m, s.memory (left+t.val)=L t)
    (hUWords : ∀ t : Fin m, s.memory (right+t.val)=U t)
    (hBefore : ∀ t : Fin m, t.val < i → U t < inner m j eta) :
    ∃ ticks final k a, execute scanProgram ticks s=some final ∧
      ticks ≤ 11*fuel+7 ∧ CompleteRep m left right k a eta L U s final := by
  induction fuel generalizing i j s with
  | zero =>
    have hiEq : i=m := by omega
    subst i
    refine ⟨1,exhaustedState s,m,j,exhausted_execute s h.pc (by rw [h.count,h.cursor]),by omega,?_⟩
    exact exhausted_complete m left right j eta L U s h hj hBefore
  | succ fuel ih =>
    by_cases hiLt : i<m
    · have hRawU : s.memory (s.indices 16+s.indices 1)=U ⟨i,hiLt⟩ := by
        rw [h.rightBase,h.cursor]
        exact hUWords ⟨i,hiLt⟩
      have hRawL : s.memory (s.indices 15+s.indices 1)=L ⟨i,hiLt⟩ := by
        rw [h.leftBase,h.cursor]
        exact hLWords ⟨i,hiLt⟩
      have hIndex : s.indices 1<s.indices 0 := by rw [h.cursor,h.count];exact hiLt
      by_cases hSkip : U ⟨i,hiLt⟩ < inner m j eta
      · have hStep := skip_execute s h.pc hIndex h.one (by rw [hRawU,h.innerRadius];exact hSkip)
        have hFrame := skip_frames s
        obtain ⟨ticks,final,k,a,hRun,hTime,hOut⟩ := ih (i+1) j (skipState s)
          (skip_rep m left right i j eta s h) (by omega) (by omega) (by omega)
          (by intro t;rw [hFrame.1];exact hLWords t)
          (by intro t;rw [hFrame.1];exact hUWords t)
          (before_after_skip L U hiLt hBefore hSkip)
        refine ⟨5+ticks,final,k,a,?_,by omega,?_⟩
        · rw [execute_add,hStep,Option.bind_some]
          exact hRun
        · exact complete_frame_trans m left right k a eta L U s (skipState s) final hOut
            hFrame.1 hFrame.2.1 hFrame.2.2
      · have hU : inner m j eta ≤ U ⟨i,hiLt⟩ := le_of_not_gt hSkip
        by_cases hExit : outer m j eta < L ⟨i,hiLt⟩
        · refine ⟨7,exitState s,i,j,?_,by omega,?_⟩
          · exact exit_execute s h.pc hIndex (by rw [hRawU,h.innerRadius];exact hU)
              (by rw [hRawL,h.outerRadius];exact hExit)
          · exact exit_complete m left right i j eta L U s h hiLt hj hBefore hMono hExit
        · have hL : L ⟨i,hiLt⟩ ≤ outer m j eta := le_of_not_gt hExit
          have hStep := hit_execute s h.pc hIndex h.one
            (by rw [hRawU,h.innerRadius];exact hU) (by rw [hRawL,h.outerRadius];exact hL)
          have hFrame := hit_frames s
          obtain ⟨ticks,final,k,a,hRun,hTime,hOut⟩ := ih (i+1) (j+1) (hitState s)
            (hit_rep m left right i j eta s h) (by omega) (by omega) (by omega)
            (by intro t;rw [hFrame.1];exact hLWords t)
            (by intro t;rw [hFrame.1];exact hUWords t)
            (before_after_hit hm he L U hiLt hBefore (hWidth ⟨i,hiLt⟩) hL)
          refine ⟨11+ticks,final,k,a,?_,by omega,?_⟩
          · rw [execute_add,hStep,Option.bind_some]
            exact hRun
          · exact complete_frame_trans m left right k a eta L U s (hitState s) final hOut
              hFrame.1 hFrame.2.1 hFrame.2.2
    · have hiEq : i=m := by omega
      subst i
      refine ⟨1,exhaustedState s,m,j,exhausted_execute s h.pc (by rw [h.count,h.cursor]),by omega,?_⟩
      exact exhausted_complete m left right j eta L U s h hj hBefore

end NLAAnnulusScanLoop
end
