module

public import SpectralRegularisation.Implementation.VectorTightNormalizationStateWork
public import SpectralRegularisation.Implementation.VectorNormalizationRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorTightNormalizationRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAVectorTightNormalizationProgram NLAVectorTightNormalizationState
open NLAVectorSquaredSumProgram NLAVectorComponentMax

structure Result (count source stride destination : ℕ)
    (initial final : MachineState) : Prop where
  countWord : final.indices 59000 = count
  destinationWord : final.indices 59600 = destination
  selected_maximum : final.registers 70 = |maximum count stride source initial.memory|
  first_positive : 0 < final.registers 70
  second_positive : 0 < final.registers 78
  scale_positive : 0 < final.registers 70*final.registers 78
  words : ∀ i < count, readComplex final.memory destination i =
    readComplex initial.memory source (stride*i)/
      ((final.registers 70*final.registers 78:ℝ):ℂ)
  squared_window : (127/128:ℝ) ≤ value count 1 destination final.memory ∧
    value count 1 destination final.memory ≤ 1
  norm_window : Real.sqrt (127/128:ℝ) ≤ Real.sqrt (value count 1 destination final.memory) ∧
    Real.sqrt (value count 1 destination final.memory) ≤ 1
  memory : ∀ a, a < destination ∨ destination+2*count ≤ a →
    final.memory a = initial.memory a
  indices : ∀ i, 85003 ≤ i → final.indices i = initial.indices i
  reals : ∀ i, 79 ≤ i → final.registers i = initial.registers i

theorem normalizationProgram_correct (count source stride destination : ℕ)
    (initial : MachineState) (hp : initial.pc = 0)
    (hc : initial.indices 59000 = count) (hs : initial.indices 59001 = source)
    (hstride : initial.indices 59002 = stride) (hdest : initial.indices 59600 = destination)
    (hStride : 1 ≤ stride)
    (hSeparate : destination+2*count ≤ source ∨ source+2*stride*count ≤ destination)
    (hPositive : 0 < value count stride source initial.memory) :
    ∃ ticks final, execute normalizationProgram ticks initial = some final ∧
      Halted normalizationProgram final ∧ final.pc = address 7 ∧
      ticks ≤ clock count ∧ Result count source stride destination initial final := by
  obtain ⟨ti,ir,hei,hhi,hpi,hci,hdi⟩ :=
    NLAVectorNormalizationRoot.normalizationProgram_correct count source stride destination
      {initial with pc:=0} rfl hc hs hstride hdest hStride hSeparate hPositive
  let i := callResult 0 1 ir
  have ei : execute normalizationProgram (ti+1) initial = some i :=
    execute_call 0 1 _ (by decide) rfl initial ir (by simpa [address] using hp) ti hei hhi
  have hic : i.indices 59000 = count := hdi.countWord
  have hid : i.indices 59600 = destination := hdi.destinationWord
  have hi70 : 0 < i.registers 70 := hdi.first_positive
  have hi78 : 0 < i.registers 78 := hdi.second_positive
  have hiw (j : ℕ) (hj : j < count) :
      readComplex i.memory destination j =
        readComplex initial.memory source (stride*j)/
          ((i.registers 70*i.registers 78:ℝ):ℂ) := hdi.words j hj
  let rs := callResult 1 2 (sumState i)
  have es : execute normalizationProgram 6 i = some rs :=
    execute_call 1 2 _ (by decide) rfl i _ rfl 5
      (sumSetup_execution i).1 (sumSetup_execution i).2
  have hsInput : NLAVectorSquaredSumData.Inputs count destination 1 {rs with pc:=0} := by
    constructor <;>
      simp [rs,sumState,callResult,relocateState,NLAToomDFSController.jumpState,hic,hid]
  obtain ⟨sr,hes,hhs,hps,hds⟩ := NLAVectorSquaredSumLoop.squaredSumProgram_correct
    count destination 1 {rs with pc:=0} rfl hsInput
  let s := callResult 2 3 sr
  have ess : execute normalizationProgram (10*count+8) rs = some s := by
    have h := execute_call 2 3 _ (by decide) rfl rs sr rfl (7+10*count) hes hhs
    have ht : (7+10*count)+1 = 10*count+8 := by omega
    rw [ht] at h
    exact h
  have sm : s.memory = i.memory := hds.memory
  have s64 : s.registers 64 = value count 1 destination i.memory := hds.sum
  have sc : s.indices 85000 = count := by
    have h := hds.indices 85000 (Or.inr (by decide))
    simpa [s,rs,sumState,callResult,relocateState,NLAToomDFSController.jumpState,hic] using h
  have sd : s.indices 85001 = destination := by
    have h := hds.indices 85001 (Or.inr (by decide))
    simpa [s,rs,sumState,callResult,relocateState,NLAToomDFSController.jumpState,hid] using h
  have sz : s.indices 85002 = 0 := by
    have h := hds.indices 85002 (Or.inr (by decide))
    simpa [s,rs,sumState,callResult,relocateState,NLAToomDFSController.jumpState] using h
  have sn (k : ℕ) (hk : 85003 ≤ k) : s.indices k = i.indices k := by
    have h := hds.indices k (Or.inr (by omega))
    simpa [s,rs,sumState,callResult,relocateState,NLAToomDFSController.jumpState,
      show k≠85000 by omega,show k≠85001 by omega,show k≠85002 by omega,
      show k≠59001 by omega,show k≠59002 by omega] using h
  have ssr (k : ℕ) (hk : 67 ≤ k) : s.registers k = i.registers k := hds.reals k (Or.inr hk)
  let rn := callResult 3 4 (refineState s)
  have en : execute normalizationProgram 3 s = some rn :=
    execute_call 3 4 _ (by decide) rfl s _ rfl 2
      (refineSetup_execution s).1 (refineSetup_execution s).2
  have rn0 : rn.registers 0 = value count 1 destination i.memory := by
    simpa [rn,refineState,callResult,relocateState,NLAToomDFSController.jumpState] using s64
  have rnb : rn.indices 84003 = 7 := by
    simp [rn,refineState,callResult,relocateState,NLAToomDFSController.jumpState]
  have hw := tight_dyadic_window count (value count 1 destination i.memory) hdi.squared_window.1 hdi.squared_window.2
  obtain ⟨tn,dr,hen,hhn,hpn,hcn,hdn⟩ := NLARootReciprocalSqrt.refinementProgram_correct
    (count+1) 7 {rn with pc:=0} rfl rnb (by simpa [rn0] using hw.1)
      (by simpa [rn0] using hw.2.1) (by simpa [rn0] using hw.2.2)
  let d := callResult 4 5 dr
  have enn : execute normalizationProgram (tn+1) rn = some d :=
    execute_call 4 5 _ (by decide) rfl rn dr rfl tn hen hhn
  have dm : d.memory = i.memory := hdn.memory_eq.trans sm
  have dn (k : ℕ) (hk : 84006 ≤ k) : d.indices k = s.indices k := by
    have h := hdn.index_frame k hk
    simpa [d,rn,refineState,callResult,relocateState,NLAToomDFSController.jumpState,
      show k≠84003 by omega] using h
  have dreal (k : ℕ) (hk : 67 ≤ k) : d.registers k = i.registers k := by
    have h := hdn.real_frame k (by omega)
    have he : d.registers k = s.registers k := by
      simpa [d,rn,refineState,callResult,relocateState,NLAToomDFSController.jumpState,
        show k≠0 by omega] using h
    exact he.trans (ssr k hk)
  have dc : d.indices 85000 = count := (dn 85000 (by decide)).trans sc
  have dd : d.indices 85001 = destination := (dn 85001 (by decide)).trans sd
  have dz : d.indices 85002 = 0 := (dn 85002 (by decide)).trans sz
  have dy : 0 < d.registers 1 := hdn.positive
  let rf := callResult 5 6 (finalScaleState d)
  have ef : execute normalizationProgram 9 d = some rf :=
    execute_call 5 6 _ (by decide) rfl d _ rfl 8
      (finalScaleSetup_execution d dz dy).1 (finalScaleSetup_execution d dz dy).2
  have rfBase : rf.indices 15 = destination := by
    simp [rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,dd]
  have rfCount : rf.indices 16 = count := by
    simp [rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,dc]
  have rfScalar : leadingValue rf = ((d.registers 1)⁻¹:ℝ) := by
    apply Complex.ext <;>
      simp [leadingValue,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState]
  have hepos : 0 < (d.registers 1)⁻¹ := inv_pos.mpr dy
  obtain ⟨fr,hef,hhf,hpf,hdf⟩ := NLAVectorRawScale.scaleProgram_correct count destination
    (((d.registers 1)⁻¹:ℝ):ℂ) {rf with pc:=0} rfl rfBase rfCount rfScalar
      (Or.inr (by exact_mod_cast ne_of_gt hepos))
  let f := callResult 6 7 fr
  have eff : execute normalizationProgram (18*count+8) rf = some f := by
    simpa using execute_call 6 7 _ (by decide) rfl rf fr rfl (18*count+7) hef hhf
  have f70 : f.registers 70 = i.registers 70 := by
    have h := hdf.registers 70 (by decide)
    simpa [f,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,
      dreal 70 (by decide)] using h
  have f78 : f.registers 78 = i.registers 78/d.registers 1 := by
    have h := hdf.registers 78 (by decide)
    simpa [f,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,
      dreal 78 (by decide)] using h
  have hfv : value count 1 destination f.memory =
      value count 1 destination i.memory*(d.registers 1)^2 := by
    have h := NLAVectorNormalizationAlgebra.scale_value count destination ((d.registers 1)⁻¹)
      {rf with pc:=0} fr (ne_of_gt hepos) hdf
    simpa only [f,rf,callResult,relocateState,NLAToomDFSController.jumpState,finalScaleState,
      dm,reciprocal_squared_value] using h
  have hres0 : 0 ≤ NLARootReciprocalSqrt.residual
      (value count 1 destination i.memory) (d.registers 1) := by
    simpa only [d,callResult,relocateState,NLAToomDFSController.jumpState,rn0] using hdn.residual_nonneg
  have hres1 : NLARootReciprocalSqrt.residual
      (value count 1 destination i.memory) (d.registers 1) ≤ (1/2:ℝ)^7 := by
    simpa only [d,callResult,relocateState,NLAToomDFSController.jumpState,rn0] using hdn.residual_small
  have hsq : (127/128:ℝ) ≤ value count 1 destination f.memory ∧
      value count 1 destination f.memory ≤ 1 := by
    rw [hfv]
    exact seven_bit_window _ _ hres0 hres1
  have e0 := NLAScalarTrialSelector.execute_trans normalizationProgram (ti+1) 6 initial i rs ei es
  have e1 := NLAScalarTrialSelector.execute_trans normalizationProgram (ti+1+6) (10*count+8)
    initial rs s e0 ess
  have e2 := NLAScalarTrialSelector.execute_trans normalizationProgram (ti+1+6+(10*count+8)) 3
    initial s rn e1 en
  have e3 := NLAScalarTrialSelector.execute_trans normalizationProgram (ti+1+6+(10*count+8)+3) (tn+1)
    initial rn d e2 enn
  have e4 := NLAScalarTrialSelector.execute_trans normalizationProgram
    (ti+1+6+(10*count+8)+3+(tn+1)) 9 initial d rf e3 ef
  have e5 := NLAScalarTrialSelector.execute_trans normalizationProgram
    (ti+1+6+(10*count+8)+3+(tn+1)+9) (18*count+8) initial rf f e4 eff
  have hlog : Nat.clog 2 (7+1) = 3 := by decide
  rw [hlog] at hcn
  refine ⟨ti+1+6+(10*count+8)+3+(tn+1)+9+(18*count+8),f,e5,program_halted f rfl,rfl,?_,?_⟩
  · unfold clock
    unfold NLAVectorNormalizationProgram.clock at hci
    omega
  · have hp70 : 0 < f.registers 70 := by rw [f70]; exact hi70
    have hp78 : 0 < f.registers 78 := by rw [f78]; exact div_pos hi78 dy
    refine ⟨?_,?_,f70.trans hdi.selected_maximum,hp70,hp78,mul_pos hp70 hp78,
      ?_,hsq,?_,?_,?_,?_⟩
    · have h := hdf.indices 59000 (by decide)
      simpa [f,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,dc] using h
    · have h := hdf.indices 59600 (by decide)
      simpa [f,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,dd] using h
    · intro j hj
      rw [f70,f78]
      have h := hdf.words j hj
      have hfword : readComplex f.memory destination j =
          readComplex i.memory destination j/(((d.registers 1)⁻¹:ℝ):ℂ) := by
        simpa only [f,rf,callResult,relocateState,NLAToomDFSController.jumpState,finalScaleState,dm] using h
      rw [hfword,hiw j hj]
      exact words_rescale _ _ _ _ hi70 hi78 dy
    · refine ⟨Real.sqrt_le_sqrt hsq.1,?_⟩
      simpa using Real.sqrt_le_sqrt hsq.2
    · intro a ha
      exact (hdf.memory a ha).trans ((congrFun dm a).trans (hdi.memory a ha))
    · intro k hk
      have h := hdf.indices k (by omega)
      simp only [rf,callResult,relocateState,NLAToomDFSController.jumpState,finalScaleState,
        Function.update_apply,ite_eq_right (show k≠59000 by omega),
        ite_eq_right (show k≠59600 by omega),ite_eq_right (show k≠15 by omega),
        ite_eq_right (show k≠16 by omega)] at h
      exact h.trans ((dn k (by omega)).trans ((sn k hk).trans (hdi.indices k (by omega))))
    · intro k hk
      have h := hdf.registers k (by omega)
      simp only [rf,callResult,relocateState,NLAToomDFSController.jumpState,finalScaleState,
        Function.update_apply,ite_eq_right (show k≠8 by omega),
        ite_eq_right (show k≠78 by omega),ite_eq_right (show k≠9 by omega)] at h
      exact h.trans ((dreal k (by omega)).trans (hdi.reals k hk))

end NLAVectorTightNormalizationRoot
end
