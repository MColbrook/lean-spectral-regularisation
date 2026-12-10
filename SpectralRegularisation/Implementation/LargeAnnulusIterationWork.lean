module

public import SpectralRegularisation.Implementation.LargeAnnulusProgressQueryCallWork
public import SpectralRegularisation.Implementation.LargeAnnulusOffsetQueryWork
public import SpectralRegularisation.Implementation.LargeAnnulusTailWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedGeometryWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedSmallRadiusWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedSharpBoundsWork

@[expose] public section

/-! Ordinary-input execution of one complete three-query iteration. The
program is fixed before degree, precision, polynomial and machine input.
All three query calls, offsets, cached endpoints and final arithmetic are
executed. Root orders are ghost postconditions, not input tables. A returned
disk has canonical occurrence mass and the prescribed displacement. The
extra conditional progress property discharges the next-query small-radius
case without treating geometric alternatives as an execution oracle.
This is one iteration; the repeated chain and median/filter loop are separate. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusIteration
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALargeAnnulusIterationProgram NLALargeAnnulusQueryCall
  NLALargeAnnulusProgressQueryCall NLALargeAnnulusOffsetQuery NLALargeAnnulusTail
  NLAAnnulusCountNormalizedOutcome NLAAnnulusTargetCounts NLARootRadiusEndpoints
  NLAThreeShellCentreMachine NLALargeAnnulusDiskMass
open scoped BigOperators

def Frame (radix m B source arena : ℕ) (p : ℂ[X]) (initial final : MachineState) : Prop :=
  (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
  (∀ x, x<arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m B arena ≤ x →
    final.memory x=initial.memory x) ∧
  (∀ i, 4805 ≤ i → final.indices i=initial.indices i) ∧
  (∀ i, 4800 ≤ i → final.registers i=initial.registers i)

def Success (radix m B source arena : ℕ) (p : ℂ[X]) (initial final : MachineState) : Prop :=
  ∃ roots : Fin m→ℂ, ∃ c : ℂ, ‖c‖≤13 ∧
    QueryFacts radix m B source arena p roots c initial final ∧ final.indices 3≠0

def Disk (m : ℕ) (p : ℂ[X]) (c : ℂ) (final : MachineState) : Prop :=
  final.indices 3=0 ∧ ∃ r0 : ℝ, 0<r0 ∧ r0≤5 ∧ final.registers 12=r0/100 ∧
    ‖outputCentre final‖≤3 ∧ r0/2≤‖outputCentre final-c‖ ∧ ‖outputCentre final-c‖≤2*r0 ∧
    ∀ a : Fin m→ℂ, p=∏ i,(X-C (a i)) →
      22*m≤25*Nat.card {i : Fin m // ‖a i-outputCentre final‖≤r0/100} ∧
      NLARootSplitNumerics.derivativeOrder m <
        Nat.card {i : Fin m // ‖a i-outputCentre final‖≤r0/100}

def ForcedProgress (m B : ℕ) (p : ℂ[X]) (c : ℂ) (final : MachineState) : Prop :=
  ∀ a : Fin m→ℂ, p=∏ i,(X-C (a i)) → ∀ r : ℝ,
    22*m≤25*Nat.card {i : Fin m // ‖a i-c‖≤r/100} →
    r≤50*threshold B → final.indices 3≠0

def Result (radix m B source arena : ℕ) (p : ℂ[X]) (c : ℂ)
    (initial : MachineState) (ticks : ℕ) (final : MachineState) : Prop :=
  Halted (iterationProgram radix) final ∧ final.pc=address radix 8 ∧
    ticks≤3*queryClock radix m B+73 ∧ Frame radix m B source arena p initial final ∧
    ForcedProgress m B p c final ∧
    (Success radix m B source arena p initial final ∨ Disk m p c final)

theorem query_frame {radix m B source arena : ℕ} {p : ℂ[X]} {roots : Fin m→ℂ}
    {c : ℂ} {initial final : MachineState}
    (h : QueryFacts radix m B source arena p roots c initial final) :
    Frame radix m B source arena p initial final :=
  ⟨h.words,h.memory_frame,h.index_frame,h.real_frame⟩

theorem frame_after_tail {radix m B source arena : ℕ} {p : ℂ[X]}
    {initial middle final : MachineState} (h : Frame radix m B source arena p initial middle)
    (hMem : final.memory=middle.memory) (hIdx : final.indices=middle.indices)
    (hReal : ∀ i, 24 ≤ i → final.registers i=middle.registers i) :
    Frame radix m B source arena p initial final := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [hMem]
    exact h.1 i hi
  · intro x hx
    exact (congrFun hMem x).trans (h.2.1 x hx)
  · intro i hi
    exact (congrFun hIdx i).trans (h.2.2.1 i hi)
  · intro i hi
    exact (hReal i (by omega)).trans (h.2.2.2 i hi)

theorem positive_pc {radix b m B source arena : ℕ} {p : ℂ[X]} {roots : Fin m→ℂ}
    {c : ℂ} {initial final : MachineState} (hb : b=0 ∨ b=2 ∨ b=4)
    (h : QueryFacts radix m B source arena p roots c initial final)
    (hPc : final.pc=nextAddress radix b final) (hTag : final.indices 3≠0) :
    final.pc=address radix 8 := by
  have hPositive : 0<final.indices 3:=Nat.pos_of_ne_zero hTag
  rw [hPc]
  simp [nextAddress,hb,h.cache.zero,hPositive]

theorem thin_pc {radix b m B source arena : ℕ} {p : ℂ[X]} {roots : Fin m→ℂ}
    {c : ℂ} {initial final : MachineState} (hb : b=0 ∨ b=2 ∨ b=4)
    (h : QueryFacts radix m B source arena p roots c initial final)
    (hPc : final.pc=nextAddress radix b final) (hTag : final.indices 3=0) :
    final.pc=address radix (b+1) := by
  rw [hPc]
  simp [nextAddress,hb,h.cache.zero,hTag]

theorem result_of_success {radix b m B source arena ticks : ℕ} {p : ℂ[X]}
    {roots : Fin m→ℂ} {c centre : ℂ} {initial final : MachineState}
    (hb : b=0 ∨ b=2 ∨ b=4)
    (h : QueryFacts radix m B source arena p roots centre initial final)
    (hCentre : ‖centre‖≤13) (hPc : final.pc=nextAddress radix b final)
    (hTag : final.indices 3≠0) (hClock : ticks≤3*queryClock radix m B+73) :
    Result radix m B source arena p c initial ticks final := by
  have hEnd:=positive_pc hb h hPc hTag
  refine ⟨program_halted radix final hEnd,hEnd,hClock,query_frame h,?_,Or.inl ?_⟩
  · intro a ha r hMass hSmall
    exact hTag
  · exact ⟨roots,centre,hCentre,h,hTag⟩

theorem iterationProgram_correct (radix m B source arena : ℕ) (hRadix : 2≤radix)
    (hm : 200<m) (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖≤1) (hC : ‖c‖≤3)
    (hSeparate : source+2*(m+1)≤arena) (initial : MachineState) (hpc : initial.pc=0)
    (hM : initial.indices 0=m) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i<m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute (iterationProgram radix) ticks initial=some final ∧
      Result radix m B source arena p c initial ticks final := by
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
        refine ⟨((q0+q1)+q2)+44,final,hRun,hHalt,hEnd,by omega,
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
          result_of_success (Or.inr (Or.inr rfl)) hF2 hBound.2 hPc2next ht2 (by omega)⟩
    · exact ⟨q0+q1,s1,hRun01,
        result_of_success (Or.inr (Or.inl rfl)) hF1 hBound.1 hPc1next ht1 (by omega)⟩
  · exact ⟨q0,s0,hRun0,result_of_success (Or.inl rfl) hF0 (hC.trans (by norm_num)) hPc0 ht0 (by omega)⟩

end NLALargeAnnulusIteration
end
