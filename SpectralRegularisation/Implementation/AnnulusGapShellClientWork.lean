module

/- Genuine endpoint specifications turn the actual conditional return into
   either a counted separated circle or a computed thin shell. The finite
   index embedding counts multiplicities. Raw-polynomial composition is later. -/
public import SpectralRegularisation.Implementation.AnnulusGapShellExecutionWork
public import SpectralRegularisation.Implementation.AnnulusShellContractWork
public import SpectralRegularisation.Implementation.AnnulusGapCircleClientWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapShellClient
open DeterministicSpectralRegularisation NLAAnnulusGapScanData NLAAnnulusGapShellMachine
  NLAAnnulusGapShellExecution NLAAnnulusShellContract NLAAnnulusGapGeometry
  NLARootRadiusEndpointContract NLAAnnulusQueryNumerics NLAAnnulusNumerics

/-- The earlier actual near-zero annulus count discharges the positive-start
promise whenever that computed count is below g. No new zero-count oracle. -/
theorem positive_start_from_query_count (m g k : ℕ) (hg : 1 ≤ g) (hgm : g ≤ m)
    (L : Fin m → ℝ) (hNonnegative : ∀ i, 0 ≤ L i) (hMono : Monotone L)
    (hZeroPrefix : ∀ cut ≤ m,(∀ i : Fin m,i.val < cut → L i=0) → cut ≤ k)
    (hkg : k < g) : 0 < L ⟨g-1,by omega⟩ := by
  apply positive_start_of_not_zero_prefix m g hg hgm L hNonnegative hMono
  intro hAll
  have := hZeroPrefix g hgm hAll
  omega

theorem gapShellProgram_enclosed (m B g h left right : ℕ) (hm : 2 ≤ m)
    (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h < m) (r : Fin m → ℝ)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs g h left right (psi m) initial)
    (hSpec : ∀ i, EndpointSpec m B (r i) (initial.memory (left+i.val)) (initial.memory (right+i.val)))
    (hMonoL : Monotone (fun i : Fin m => initial.memory (left+i.val)))
    (hMonoU : Monotone (fun i : Fin m => initial.memory (right+i.val)))
    (hPositive : 0 < initial.memory (left+(g-1)))
    (cap : ℝ) (hCap : ∀ i : Fin m, initial.memory (left+i.val) ≤ cap) :
    ∃ ticks final,execute gapShellProgram ticks initial=some final ∧ Halted gapShellProgram final ∧
      final.pc=26 ∧ ticks ≤ 9*(h+1-g)+17 ∧ final.memory=initial.memory ∧
      final.indices 15=left ∧ final.indices 16=right ∧
      (∀ i,i ≤ 2 ∨ 20 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,4 ≤ i → final.registers i=initial.registers i) ∧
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
        Nonempty ({i : Fin m // r i < final.registers 2} ≃ Fin k)) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hMemory,hLeft,hRight,hNats,hReals,hCases⟩ :=
    gapShellProgram_correct g h left right (psi m) (by omega) initial hpc hInput
  refine ⟨ticks,final,hRun,hHalt,hPc,hClock,hMemory,hLeft,hRight,hNats,hReals,?_⟩
  rcases hCases with hNone|hFound
  · rcases hNone with ⟨hFlag,hCursor,hLow,hHigh,hNoGap⟩
    have hShell := no_gap_shell_from_specs m B g h left right hm hg hgh hhm r initial.memory
      hSpec hMonoL hMonoU hPositive (by intro k hLo hHi;simpa only [mul_comm] using hNoGap k hLo hHi)
    rw [←hLow,←hHigh] at hShell
    exact Or.inl ⟨hFlag,hCursor,hShell⟩
  · rcases hFound with ⟨k,hgk,hkh,hFlag,hCursor,hGap,hMidpoint,hPrevious⟩
    have hkm : k < m := hkh.trans_lt hhm
    let prev : Fin m := ⟨k-1,by omega⟩
    let cut : Fin m := ⟨k,hkm⟩
    let L : Fin m → ℝ := fun i => initial.memory (left+i.val)
    let U : Fin m → ℝ := fun i => initial.memory (right+i.val)
    have hUPositive : 0 < U prev := (endpoint_nonnegative_positive m B (r prev) (L prev) (U prev) (hSpec prev)).2
    have hGapValues : psi m*U prev ≤ L cut := by simpa only [mul_comm] using hGap
    have hValue : final.registers 2=(U prev+L cut)/2 := hMidpoint
    obtain ⟨hPos,hUR,hRL,hInner,hOuter⟩ := gap_midpoint_margins m hm (U prev) (L cut) hUPositive hGapValues
    rw [←hValue] at hPos hUR hRL hInner hOuter
    have hSigma : 0 < separationFraction m*final.registers 2 :=
      mul_pos (separationFraction_positive m hm) hPos
    have hStrictInner : (1-separationFraction m)*final.registers 2 < final.registers 2 := by nlinarith only [hSigma]
    have hStrictOuter : final.registers 2 < (1+separationFraction m)*final.registers 2 := by nlinarith only [hSigma]
    obtain ⟨hIn,hOut,hIff⟩ := enclosed_gap_split m k (by omega) hkm r L U hMonoL hMonoU
      (fun i => (hSpec i).1) (fun i => (hSpec i).2.1) (final.registers 2)
      ((1-separationFraction m)*final.registers 2) ((1+separationFraction m)*final.registers 2)
      hInner hOuter hStrictInner hStrictOuter
    exact Or.inr ⟨k,hgk,hkh,hFlag,hCursor,hPos,hRL.trans_le (hCap cut),hIn,hOut,hIff,
      NLAAnnulusGapCircleClient.prefix_count_equiv m k hkm.le r (final.registers 2) hIff⟩

end NLAAnnulusGapShellClient
end
