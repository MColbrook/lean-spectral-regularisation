module

/- Attributed source port of BatchedCoreCrossPackingExecutionWork; original pinned source SHA256 beeafd7cbca29772f25eccf0c20eb41c424eb9736b13ce9f1b0609b850a6e02a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreCrossPackingControlWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreCrossPackingExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreCrossPackingProgram NLAFFTClientBatchedCoreCrossPackingData
open NLAFFTClientBatchedCoreCrossPackingControl

/-- Both channel families are materialized from ordinary arrays. Their
row counts may differ. All dimensions, including the zero cases, are runtime
inputs to this one fixed program; no prepared low/high array is supplied. -/
theorem packingProgram_correct (a b g h vs ws vo wo : ℕ) (s : MachineState)
    (hVBefore : vs+4*h*(a*g) ≤ vo) (hWBefore : ws+4*h*(b*g) ≤ vo)
    (hOutputs : vo+4*h*(a*g) ≤ wo) (hpc : s.pc=0)
    (ha : s.indices 0=a) (hb : s.indices 1=b) (hg : s.indices 2=g) (hh : s.indices 3=h)
    (hvs : s.indices 15=vs) (hws : s.indices 16=ws)
    (hvo : s.indices 17=vo) (hwo : s.indices 18=wo) :
    ∃ ticks t, execute packingProgram ticks s=some t ∧ Halted packingProgram t ∧
      ticks ≤ 24*h*(a*g)+(b*g)*(24*h+26)+52 ∧
      (∀ z<4*h*(a*g), t.memory (vo+z)=s.memory (vs+z)) ∧
      NLAFFTClientBatchedCoreHalfSwapData.Swapped t.memory s.memory ws wo (b*g) h ∧
      t.indices 0=a ∧ t.indices 1=b ∧ t.indices 2=2*g ∧ t.indices 3=h ∧
      t.indices 15=vo ∧ t.indices 16=wo ∧
      (∀ z, (z<vo ∨ vo+4*h*(a*g) ≤ z) →
        (z<wo ∨ wo+4*h*(b*g) ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 12600 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hvoWo : vo ≤ wo := by omega
  obtain ⟨u,heSetup,hpu,hcu,hmu,hru,hiu⟩ :=
    setup_execute a b g h vs ws vo wo s hpc ha hb hg hh hvs hws hvo hwo
  obtain ⟨cv,heCV,hpcCV,hmCV,hrCV,hiCV,ixCV⟩ := settings_execute copyAssignments 1 2
    (by decide) rfl (by simp [copyAssignments,destination]) u hpu
  have heCV' : execute packingProgram 4 u=some cv := by simpa [copyAssignments] using heCV
  have hReadyV : cv.indices 0=4*h*(a*g) ∧ cv.indices 15=vs ∧ cv.indices 16=vo := by
    rw [ixCV]
    exact copy_ready a b g h vs ws vo wo u hcu
  have hcCV := cached_transfer a b g h vs ws vo wo u cv hcu hiCV
  obtain ⟨tv,v,hCopy,hhCopy,hVWords,hmV,hDimV,hiV,htV⟩ := copyWordsProgram_correct
    (4*h*(a*g)) vs vo {cv with pc:=0} rfl hReadyV.1 hReadyV.2.1 hReadyV.2.2 (Or.inr hVBefore)
  have hrV := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 32 tv
    {cv with pc:=0} v NLAFFTClientPolynomialArrayInterpolationCopy.copy_real_writes hCopy
  have heV := execute_call 2 3 copyWordsProgram (by decide) rfl cv v hpcCV tv hCopy hhCopy
  let copied := callResult 2 3 v
  have hcV : Cached a b g h vs ws vo wo copied := by
    apply cached_transfer a b g h vs ws vo wo cv copied hcCV
    intro i hi
    exact hiV i (by omega)
  obtain ⟨cw,heCW,hpcCW,hmCW,hrCW,hiCW,ixCW⟩ := settings_execute swapAssignments 3 4
    (by decide) rfl (by simp [swapAssignments,destination]) copied rfl
  have heCW' : execute packingProgram 5 copied=some cw := by simpa [swapAssignments] using heCW
  have hReadyW : cw.indices 0=b*g ∧ cw.indices 1=h ∧ cw.indices 15=ws ∧ cw.indices 16=wo := by
    rw [ixCW]
    exact swap_ready a b g h vs ws vo wo copied hcV
  have hcCW := cached_transfer a b g h vs ws vo wo copied cw hcV hiCW
  obtain ⟨tw,w,heW,hhW,htW,hWWords,hmW,hiW,hrW⟩ :=
    NLAFFTClientBatchedCoreHalfSwapExecution.swapProgram_correct (b*g) h ws wo {cw with pc:=0}
      (by omega) rfl hReadyW.1 hReadyW.2.1 hReadyW.2.2.1 hReadyW.2.2.2
  have heSwap := execute_call 4 5 NLAFFTClientBatchedCoreHalfSwapProgram.swapProgram
    (by decide) rfl cw w hpcCW tw heW hhW
  let swapped := callResult 4 5 w
  have hcW : Cached a b g h vs ws vo wo swapped := by
    apply cached_transfer a b g h vs ws vo wo cw swapped hcCW
    intro i hi
    exact hiW i (by omega)
  obtain ⟨t,heReturn,hpt,hmT,hrT,hiT,ixT⟩ := settings_execute returnAssignments 5 6
    (by decide) rfl (by simp [returnAssignments,destination]) swapped rfl
  have heReturn' : execute packingProgram 7 swapped=some t := by simpa [returnAssignments] using heReturn
  have hReturned : t.indices 0=a ∧ t.indices 1=b ∧ t.indices 2=2*g ∧ t.indices 3=h ∧
      t.indices 15=vo ∧ t.indices 16=wo := by
    rw [ixT]
    exact return_ready a b g h vs ws vo wo swapped hcW
  have hExec : execute packingProgram (17+4+(tv+1)+5+(tw+1)+7) s=some t := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,
      heSetup,Option.bind_some,heCV',Option.bind_some,heV,Option.bind_some,
      heCW',Option.bind_some,heSwap,Option.bind_some]
    exact heReturn'
  have hCWBefore (z : ℕ) (hz : z<vo) : cw.memory z=s.memory z := by
    exact (congrFun hmCW z).trans ((hmV z (Or.inl hz)).trans
      ((congrFun hmCV z).trans (congrFun hmu z)))
  refine ⟨17+4+(tv+1)+5+(tw+1)+7,t,hExec,program_halted t hpt,?_,?_,?_,
    hReturned.1,hReturned.2.1,hReturned.2.2.1,hReturned.2.2.2.1,
    hReturned.2.2.2.2.1,hReturned.2.2.2.2.2,?_,?_,?_⟩
  · have hScale : 6*(4*h*(a*g))=24*h*(a*g) := by ring
    rw [hScale] at htV
    omega
  · intro z hz
    change t.memory (vo+z)=s.memory (vs+z)
    exact (congrFun hmT _).trans ((hmW _ (Or.inl (by omega))).trans
      ((congrFun hmCW _).trans ((hVWords z hz).trans ((congrFun hmCV _).trans (congrFun hmu _)))))
  · intro row hrow z hz
    have hbnd := Nat.mul_le_mul_left (4*h) (show row+1 ≤ b*g by omega)
    have hSourceHigh : ws+4*h*row+2*h+z<vo := by nlinarith only [hbnd,hWBefore,hz]
    have hSourceLow : ws+4*h*row+z<vo := by nlinarith only [hbnd,hWBefore,hz]
    constructor
    · exact (congrFun hmT _).trans ((hWWords row hrow z hz).1.trans (hCWBefore _ hSourceHigh))
    · exact (congrFun hmT _).trans ((hWWords row hrow z hz).2.trans (hCWBefore _ hSourceLow))
  · intro z hzv hzw
    exact (congrFun hmT z).trans ((hmW z hzw).trans ((congrFun hmCW z).trans
      ((hmV z hzv).trans ((congrFun hmCV z).trans (congrFun hmu z)))))
  · intro i hi
    exact (hiT i (by omega)).trans ((hiW i (by omega)).trans ((hiCW i (by omega)).trans
      ((hiV i (by omega)).trans ((hiCV i (by omega)).trans (hiu i hi)))))
  · intro i hi
    exact (congrFun hrT i).trans ((hrW i hi).trans ((congrFun hrCW i).trans
      ((hrV i hi).trans ((congrFun hrCV i).trans (congrFun hru i)))))

end NLAFFTClientBatchedCoreCrossPackingExecution
