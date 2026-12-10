module

/- Actual tail of the finite raw-polynomial triage controller: compute psi,
   load ordinary cached g/h into the scan arguments, execute circle-or-shell.
   The positive endpoint promise is discharged from the earlier query later.
   The complete output proposition is retained from GapShellClient verbatim. -/
public import SpectralRegularisation.Implementation.AnnulusTriageControlWork
public import SpectralRegularisation.Implementation.AnnulusGapShellClientWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusTriageTail
open DeterministicSpectralRegularisation NLAAnnulusTriageProgram NLAAnnulusTriageControl
  NLAAnnulusGapShellClient NLARootRadiusEndpointContract NLAAnnulusQueryNumerics
  NLAAnnulusNumerics

def ArrayOutcome (m g h : ℕ) (r : Fin m → ℝ) (cap : ℝ) (final : MachineState) : Prop :=
  ((final.indices 3=0 ∧ final.indices 4=h+1 ∧
        0 < final.registers 0 ∧ final.registers 0 ≤ final.registers 1 ∧
        final.registers 1 ≤ (1+1/(2:ℝ)^18)*final.registers 0 ∧
        (∀ i : Fin m,g-1 ≤ i.val → i.val ≤ h → final.registers 0 ≤ r i ∧ r i ≤ final.registers 1) ∧
        ∃ f : Fin (h-g+2) → Fin m,Function.Injective f ∧
          ∀ i,final.registers 0 ≤ r (f i) ∧ r (f i) ≤ final.registers 1) ∨
       ∃ k,g ≤ k ∧ k ≤ h ∧ final.indices 3=1 ∧ final.indices 4=k ∧
        0 < final.registers 2 ∧ final.registers 2 < cap ∧
        (∀ i : Fin m,i.val < k → r i ≤ (1-separationFraction m)*final.registers 2) ∧
        (∀ i : Fin m,k ≤ i.val → (1+separationFraction m)*final.registers 2 ≤ r i) ∧
        (∀ i : Fin m,r i < final.registers 2 ↔ i.val < k) ∧
        Nonempty ({i : Fin m // r i < final.registers 2} ≃ Fin k))

theorem tail_from_arrays (radix m B g h left right : ℕ) (hm : 2 ≤ m)
    (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h < m) (r : Fin m → ℝ)
    (s : MachineState) (hpc : s.pc=address radix 2) (hCount : s.indices 0=m)
    (hG : s.indices 4401=g) (hH : s.indices 4402=h) (hZero : s.indices 4609=0)
    (hLeft : s.indices 15=left) (hRight : s.indices 16=right)
    (hSpec : ∀ i, EndpointSpec m B (r i) (s.memory (left+i.val)) (s.memory (right+i.val)))
    (hMonoL : Monotone (fun i : Fin m => s.memory (left+i.val)))
    (hMonoU : Monotone (fun i : Fin m => s.memory (right+i.val)))
    (hPositive : 0 < s.memory (left+(g-1))) (cap : ℝ)
    (hCap : ∀ i : Fin m, s.memory (left+i.val) ≤ cap) :
    ∃ ticks final, execute (triageProgram radix) ticks s=some final ∧
      Halted (triageProgram radix) final ∧ final.pc=address radix 5 ∧
      ticks ≤ 9*(h+1-g)+28 ∧ final.memory=s.memory ∧
      final.indices 15=left ∧ final.indices 16=right ∧
      (∀ i, 20 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) ∧ ArrayOutcome m g h r cap final := by
  obtain ⟨psiResult,hPsi,hPsiHalt,hPsiPc,hPsiValue,hPsiMemory,hPsiIndices,hPsiReals⟩ :=
    NLAAnnulusPsiMachine.psiProgram_correct m (by omega) {s with pc:=0} rfl hCount
  let s2 := returned radix 2 psiResult
  have he2 : execute (triageProgram radix) 7 s=some s2 :=
    execute_call radix 2 NLAAnnulusPsiMachine.psiProgram (by decide) (by decide) rfl
      s psiResult hpc 6 hPsi hPsiHalt
  let ready := prepared radix s2
  have he3 : execute (triageProgram radix) 3 s2=some ready := setup_call radix s2 rfl
  have hG2 : s2.indices 4401=g := (congrFun hPsiIndices 4401).trans hG
  have hH2 : s2.indices 4402=h := (congrFun hPsiIndices 4402).trans hH
  have hZero2 : s2.indices 4609=0 := (congrFun hPsiIndices 4609).trans hZero
  obtain ⟨hReadyPc,hReadyG,hReadyH⟩ := prepared_values radix g h s2 hG2 hH2 hZero2
  obtain ⟨hReadyMemory,hReadyReals⟩ := prepared_memory_reals radix s2
  have hMemory : ready.memory=s.memory := hReadyMemory.trans hPsiMemory
  have hReadyLeft : ready.indices 15=left :=
    (prepared_index_frame radix s2 15 (by decide) (by decide)).trans ((congrFun hPsiIndices 15).trans hLeft)
  have hReadyRight : ready.indices 16=right :=
    (prepared_index_frame radix s2 16 (by decide) (by decide)).trans ((congrFun hPsiIndices 16).trans hRight)
  have hReadyPsi : ready.registers 5=psi m := (congrFun hReadyReals 5).trans hPsiValue
  obtain ⟨ticks,result,hGap,hGapHalt,hGapPc,hClock,hGapMemory,hGapLeft,hGapRight,hGapIndices,hGapReals,hOutcome⟩ :=
    gapShellProgram_enclosed m B g h left right hm hg hgh hhm r {ready with pc:=0} rfl
      ⟨hReadyG,hReadyH,hReadyLeft,hReadyRight,hReadyPsi⟩
      (by simpa only [hMemory] using hSpec) (by simpa only [hMemory] using hMonoL)
      (by simpa only [hMemory] using hMonoU) (by simpa only [hMemory] using hPositive)
      cap (by simpa only [hMemory] using hCap)
  let final := returned radix 4 result
  have he4 : execute (triageProgram radix) (ticks+1) ready=some final :=
    execute_call radix 4 NLAAnnulusGapShellMachine.gapShellProgram (by decide) (by decide) rfl
      ready result hReadyPc ticks hGap hGapHalt
  refine ⟨7+(3+(ticks+1)),final,?_,program_halted radix final rfl,rfl,by omega,
    hGapMemory.trans hMemory,hGapLeft,hGapRight,?_,?_,hOutcome⟩
  · rw [execute_add,he2,Option.bind_some,execute_add,he3,Option.bind_some]
    exact he4
  · intro i hi
    exact (hGapIndices i (Or.inr hi)).trans
      ((prepared_index_frame radix s2 i (by omega) (by omega)).trans (congrFun hPsiIndices i))
  · intro i hi
    exact (hGapReals i (by omega)).trans
      ((congrFun hReadyReals i).trans (hPsiReals i (by omega) (by omega) (by omega)))

end NLAAnnulusTriageTail
end
