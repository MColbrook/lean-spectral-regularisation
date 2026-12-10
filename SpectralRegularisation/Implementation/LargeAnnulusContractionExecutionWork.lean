module

public import SpectralRegularisation.Implementation.LargeAnnulusIterationWork

@[expose] public section

/-! Extension of the checked ordinary-input iteration with its first-shell
contraction postcondition. The controller and all earlier proofs are reused.
The extension follows the same actual calls, preserving their extra first
query facts; it does not assume a future execution or a supplied root order.
The inherited execution proof text is attributed to LargeAnnulusIterationWork
and is not counted as a second independent proof of its old conclusions. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusContractionExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALargeAnnulusIterationProgram NLALargeAnnulusQueryCall NLALargeAnnulusIteration
  NLALargeAnnulusProgressQueryCall NLALargeAnnulusOffsetQuery NLALargeAnnulusTail
  NLAAnnulusCountNormalizedOutcome NLAAnnulusTargetCounts NLARootRadiusEndpoints
  NLAThreeShellCentreMachine NLALargeAnnulusDiskMass
open scoped BigOperators

def Contractive (m : ℕ) (p : ℂ[X]) (c : ℂ) (final : MachineState) : Prop :=
  ∀ a : Fin m→ℂ,p=∏ i,(X-C (a i)) → ∀ R : ℝ,0<R →
    22*m≤25*Nat.card {i : Fin m // ‖a i-c‖≤R} →
    final.indices 3=0 → final.registers 12≤R/50

theorem contractive_of_success {m : ℕ} {p : ℂ[X]} {c : ℂ} {final : MachineState}
    (hTag : final.indices 3≠0) : Contractive m p c final := by
  intro a ha R hR hMass hZero
  exact False.elim (hTag hZero)

theorem contractive_of_first_shell {radix m B source arena : ℕ} (hm : 200<m)
    (p : ℂ[X]) (c : ℂ) (roots : Fin m→ℂ) (initial query final : MachineState)
    (hFacts : QueryFacts radix m B source arena p roots c initial query)
    (hThin : query.indices 3=0) (hRadius : final.registers 12=query.registers 1/100) :
    Contractive m p c final := by
  intro a ha R hR hMass hZero
  have hScale : 100*R/100=R := by ring
  have hScaled : 22*m≤25*Nat.card {i : Fin m // ‖a i-c‖≤(100*R)/100} := by
    simpa only [hScale] using hMass
  have hNext:=NLAAnnulusCountNormalizedGeometry.next_thin_shell_contracts hm p a roots
    ha hFacts.factor c (100*R) _ (by positivity) query hScaled hFacts.geometric hThin
  rw [hRadius]
  nlinarith [hNext.2]

theorem iterationProgram_correct_contractive (radix m B source arena : ℕ) (hRadix : 2≤radix)
    (hm : 200<m) (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖≤1) (hC : ‖c‖≤3)
    (hSeparate : source+2*(m+1)≤arena) (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 0=m) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i<m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute (iterationProgram radix) ticks initial=some final ∧
      Result radix m B source arena p c initial ticks final ∧ Contractive m p c final := by
  obtain ⟨roots0,q0,s0,hRun0,hClock0,hF0,hPc0,hReals0,hPath0⟩:=
    query_call_with_progress radix 0 m B source arena (Or.inl rfl) hRadix (by omega)
      p c hMonic hDegree hUnit (hC.trans (by norm_num)) hSeparate initial
      (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
      hM hSource hArena hB hCentre hWords
  by_cases ht0 : s0.indices 3=0
  · have hPc1 : s0.pc=address radix 1:=thin_pc (Or.inl rfl) hF0 hPc0 ht0
    have hBound:=NLAAnnulusCountNormalizedSharpBounds.shell_offsets_norm_le_thirteen
      roots0 c _ s0 hF0.unit hC hF0.geometric ht0
    obtain ⟨hr0,hr5⟩:=NLAAnnulusCountNormalizedShellBounds.shell_outer_radius_le_five
      roots0 c _ s0 hF0.unit hC hF0.geometric ht0
    obtain ⟨roots1,q1,s1,hRun1,hClock1,hF1,hPc1next,hSavedC1,hSavedR1,hSavedA0⟩:=
      real_query_step radix m B source arena hRadix (by omega) p c hMonic hDegree hUnit
        hSeparate roots0 initial s0 hF0 hPc1 (hBound.1.trans (by norm_num))
    have hRun01 : execute (iterationProgram radix) (q0+q1) initial=some s1 := by
      rw [execute_add,hRun0,Option.bind_some]
      exact hRun1
    by_cases ht1 : s1.indices 3=0
    · have hPc3 : s1.pc=address radix 3:=thin_pc (Or.inr (Or.inl rfl)) hF1 hPc1next ht1
      obtain ⟨roots2,q2,s2,hRun2,hClock2,hF2,hPc2next,hSavedC2,hSavedR2,hKeepA0,hSavedA1,hSavedB1⟩:=
        imaginary_query_step radix m B source arena hRadix (by omega) p c (s0.registers 1)
          hMonic hDegree hUnit hSeparate roots1 initial s1 hF1 hPc3 hSavedC1 hSavedR1
          (hBound.2.trans (by norm_num))
      have hRun012 : execute (iterationProgram radix) ((q0+q1)+q2) initial=some s2 := by
        rw [execute_add,hRun01,Option.bind_some]
        exact hRun2
      by_cases ht2 : s2.indices 3=0
      · have hPc5 : s2.pc=address radix 5:=thin_pc (Or.inr (Or.inr rfl)) hF2 hPc2next ht2
        obtain ⟨final,hTail,hHalt,hEnd,hY,hR,hMem,hIdx,hReal⟩:=
          tail_correct radix s2 hPc5 (by rw [hSavedR2];exact hr0)
        have hRun : execute (iterationProgram radix) (((q0+q1)+q2)+44) initial=some final := by
          rw [execute_add,hRun012,Option.bind_some]
          exact hTail
        have hActualY : outputCentre final=queryCentre c s0 s1 s2 := by
          rw [hY]
          unfold computedCentre queryCentre
          rw [hSavedC2,hSavedR2,hKeepA0,hSavedA0,hSavedA1,hSavedB1]
          rfl
        obtain ⟨hPos,hFive,hOffset0,hOffset1,hNormY,hMass0,hMass,hDerivative,hMove0,hMove1⟩:=
          NLAAnnulusCountNormalizedGeometry.three_thin_geometry hm p roots0 roots0 roots1 roots2
            hF0.factor hF0.factor hF1.factor hF2.factor hF0.unit hF0.unit c hC _ _ _ s0 s1 s2
            hF0.geometric hF1.geometric hF2.geometric ht0 ht1 ht2
        have hRadius : final.registers 12=s0.registers 1/100 :=
          hR.trans (congrArg (fun x : ℝ=>x/100) hSavedR2)
        have hContract:=contractive_of_first_shell hm p c roots0 initial s0 final hF0 ht0 hRadius
        refine ⟨((q0+q1)+q2)+44,final,hRun,?_,hContract⟩
        refine ⟨hHalt,hEnd,by omega,
          frame_after_tail (query_frame hF2) hMem hIdx hReal,?_,Or.inr ?_⟩
        · intro a ha r hMassSmall hSmall
          have hNoThin:=NLAAnnulusCountNormalizedSmallRadius.transported_mass_forces_positive_tag
            hm p a roots0 ha hF0.factor c r s0 hF0.order hF0.endpoints hPath0 hMassSmall hSmall
          exact False.elim (hNoThin ht0)
        · refine ⟨?_,s0.registers 1,hPos,hFive,?_,?_,?_,?_,?_⟩
          · exact (congrFun hIdx 3).trans ht2
          · exact hR.trans (congrArg (fun x : ℝ=>x/100) hSavedR2)
          · rw [hActualY]
            exact hNormY
          · rw [hActualY]
            exact hMove0
          · rw [hActualY]
            exact hMove1
          · intro a ha
            have hCard:=NLARootOccurrenceAlignment.root_predicate_card_eq p a roots0 ha hF0.factor
              (fun z=>‖z-queryCentre c s0 s1 s2‖≤s0.registers 1/100)
            rw [hActualY,←hCard]
            exact ⟨hMass,hDerivative⟩
      · exact ⟨(q0+q1)+q2,s2,hRun012,
          result_of_success (Or.inr (Or.inr rfl)) hF2 hBound.2 hPc2next ht2 (by omega),contractive_of_success ht2⟩
    · exact ⟨q0+q1,s1,hRun01,
        result_of_success (Or.inr (Or.inl rfl)) hF1 hBound.1 hPc1next ht1 (by omega),contractive_of_success ht1⟩
  · exact ⟨q0,s0,hRun0,result_of_success (Or.inl rfl) hF0 (hC.trans (by norm_num)) hPc0 ht0 (by omega),contractive_of_success ht0⟩

end NLALargeAnnulusContractionExecution
end
