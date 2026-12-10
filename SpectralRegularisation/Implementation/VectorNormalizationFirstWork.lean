module

public import SpectralRegularisation.Implementation.VectorNormalizationStateWork
public import SpectralRegularisation.Implementation.VectorNormalizationAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorNormalizationFirst
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAVectorNormalizationProgram NLAVectorNormalizationState
open NLAVectorNormalizationAlgebra NLAVectorSquaredSumProgram NLAVectorComponentMax

structure Result (count source stride destination : ℕ)
    (initial final : MachineState) : Prop where
  pc : final.pc = address 5
  countWord : final.indices 59000 = count
  destinationWord : final.indices 59600 = destination
  zero : final.indices 59690 = 0
  maximumWord : final.registers 70 = |maximum count stride source initial.memory|
  positive : 0 < final.registers 70
  words : ∀ i < count, readComplex final.memory destination i =
    readComplex initial.memory source (stride*i)/(final.registers 70:ℂ)
  calibration : 1 ≤ value count 1 destination final.memory ∧
    value count 1 destination final.memory ≤ 2*(count:ℝ)
  memory : ∀ a, a < destination ∨ destination+2*count ≤ a →
    final.memory a = initial.memory a
  indices : ∀ i, 59700 ≤ i → final.indices i = initial.indices i
  reals : ∀ i, 79 ≤ i → final.registers i = initial.registers i

theorem first_execute (count source stride destination : ℕ) (initial : MachineState)
    (hp : initial.pc = address 0) (hc : initial.indices 59000 = count)
    (hs : initial.indices 59001 = source) (hstride : initial.indices 59002 = stride)
    (hdest : initial.indices 59600 = destination) (hStride : 1 ≤ stride)
    (hSeparate : destination+2*count ≤ source ∨ source+2*stride*count ≤ destination)
    (hPositive : 0 < value count stride source initial.memory) :
    ∃ ticks final, execute normalizationProgram ticks initial = some final ∧
      ticks ≤ 43*count+41 ∧ Result count source stride destination initial final := by
  obtain ⟨tm, mr, hem, hhm, hpm, hcm, hdm⟩ :=
    NLAVectorComponentMaxRoot.maxProgram_correct count source stride
      {initial with pc:=0} rfl hc hs hstride
  let m := callResult 0 1 mr
  have em : execute normalizationProgram (tm+1) initial = some m :=
    execute_call 0 1 _ (by decide) rfl initial mr hp tm hem hhm
  have hm : m.memory = initial.memory := hdm.memory
  have hm70 : m.registers 70 = |maximum count stride source initial.memory| := hdm.maximumWord
  have hmc : m.indices 59000 = count := hdm.countWord
  have hn (i : ℕ) (hi : i < 59500 ∨ 59506 ≤ i) :
      m.indices i = initial.indices i := hdm.indices i hi
  have hmr (i : ℕ) (hi : i < 70 ∨ 77 ≤ i) :
      m.registers i = initial.registers i := hdm.reals i hi
  have hcpos : 0 < m.registers 70 := by
    rw [hm70]
    exact positive_maximum count stride source initial.memory hPositive
  let rg := callResult 1 2 (gatherState m)
  have eg : execute normalizationProgram 6 m = some rg :=
    execute_call 1 2 _ (by decide) rfl m (gatherState m) rfl 5
      (gatherSetup_execution m).1 (gatherSetup_execution m).2
  have hgc : ({rg with pc:=0} : MachineState).indices 0 = count := by
    simpa [rg,gatherState,callResult,relocateState,NLAToomDFSController.jumpState] using hmc
  have hgs : ({rg with pc:=0} : MachineState).indices 16 = source := by
    simpa [rg,gatherState,callResult,relocateState,NLAToomDFSController.jumpState,hs] using hn 59001 (Or.inl (by decide))
  have hgd : ({rg with pc:=0} : MachineState).indices 17 = destination := by
    simpa [rg,gatherState,callResult,relocateState,NLAToomDFSController.jumpState,hdest] using hn 59600 (Or.inr (by decide))
  have hgstride : ({rg with pc:=0} : MachineState).indices 20 = stride := by
    simpa [rg,gatherState,callResult,relocateState,NLAToomDFSController.jumpState,hstride] using hn 59002 (Or.inl (by decide))
  obtain ⟨tg,gr,heg,hhg,hpg,hgw,hgm,hg0,hgn,hgr,hcg⟩ :=
    NLAToomStridedGather.gatherProgram_correct count source destination stride
      {rg with pc:=0} rfl hgc hgs hgd hgstride hStride hSeparate
  let g := callResult 2 3 gr
  have egg : execute normalizationProgram (tg+1) rg = some g :=
    execute_call 2 3 _ (by decide) rfl rg gr rfl tg heg hhg
  have hwg (i : ℕ) (hi : i < count) :
      readComplex g.memory destination i = readComplex initial.memory source (stride*i) := by
    have hw := hgw i hi
    simpa only [g,rg,callResult,relocateState,NLAToomDFSController.jumpState,
      gatherState,NLAToomStridedGather.complexWord,readComplex,hm] using hw
  have hg70 : g.registers 70 = m.registers 70 := hgr 70 (by decide)
  have hgN (i : ℕ) (hi : 7 ≤ i) : g.indices i = (gatherState m).indices i := hgn i hi
  have hgz : g.indices 59690 = 0 := by
    simpa [gatherState] using hgN 59690 (by decide)
  let rs := callResult 3 4 (firstScaleState g)
  have es : execute normalizationProgram 5 g = some rs :=
    execute_call 3 4 _ (by decide) rfl g (firstScaleState g) rfl 4
      (firstScaleSetup_execution g hgz).1 (firstScaleSetup_execution g hgz).2
  have rsBase : rs.indices 15 = destination := by
    have h := hgN 59600 (by decide)
    simp only [gatherState,Function.update_apply] at h
    simpa [rs,firstScaleState,callResult,relocateState,NLAToomDFSController.jumpState,
      h,hn 59600 (Or.inr (by decide)),hdest]
  have rsCount : rs.indices 16 = count := by
    have h := hgN 59000 (by decide)
    simp only [gatherState,Function.update_apply] at h
    simpa [rs,firstScaleState,callResult,relocateState,NLAToomDFSController.jumpState,
      h,hmc]
  have rsScalar : leadingValue rs = (m.registers 70:ℂ) := by
    apply Complex.ext <;>
      simp [leadingValue,rs,firstScaleState,callResult,relocateState,
        NLAToomDFSController.jumpState,hg70]
  obtain ⟨sr,hes,hhs,hps,hds⟩ := NLAVectorRawScale.scaleProgram_correct count destination
    (m.registers 70:ℂ) {rs with pc:=0} rfl rsBase rsCount rsScalar
      (Or.inr (by exact_mod_cast ne_of_gt hcpos))
  let f := callResult 4 5 sr
  have ess : execute normalizationProgram (18*count+8) rs = some f := by
    simpa using execute_call 4 5 _ (by decide) rfl rs sr rfl (18*count+7) hes hhs
  have hf70 : f.registers 70 = m.registers 70 := by
    have h := hds.registers 70 (by decide)
    simpa [f,rs,firstScaleState,callResult,relocateState,NLAToomDFSController.jumpState,hg70] using h
  have hvg : value count 1 destination g.memory = value count stride source initial.memory :=
    value_congr count destination 1 source stride g.memory initial.memory (by
      intro i hi
      simpa using hwg i hi)
  have hvs : value count 1 destination f.memory =
      value count stride source initial.memory/(m.registers 70)^2 := by
    have hv := scale_value count destination (m.registers 70) {rs with pc:=0} sr
      (ne_of_gt hcpos) hds
    simpa only [f,rs,callResult,relocateState,NLAToomDFSController.jumpState,
      firstScaleState,hvg] using hv
  have hcal := dimension_calibration count stride source initial.memory hPositive
  rw [scaled_value count stride source initial.memory _ (ne_of_gt
    (positive_maximum count stride source initial.memory hPositive))] at hcal
  have hcalf : 1 ≤ value count 1 destination f.memory ∧
      value count 1 destination f.memory ≤ 2*(count:ℝ) := by
    rw [hvs,hm70]
    exact hcal
  have e0 := NLAScalarTrialSelector.execute_trans normalizationProgram (tm+1) 6 initial m rg em eg
  have e1 := NLAScalarTrialSelector.execute_trans normalizationProgram (tm+1+6) (tg+1)
    initial rg g e0 egg
  have e2 := NLAScalarTrialSelector.execute_trans normalizationProgram (tm+1+6+(tg+1)) 5
    initial g rs e1 es
  have e3 := NLAScalarTrialSelector.execute_trans normalizationProgram (tm+1+6+(tg+1)+5)
    (18*count+8) initial rs f e2 ess
  refine ⟨tm+1+6+(tg+1)+5+(18*count+8),f,e3,by omega,?_⟩
  refine ⟨rfl,?_,?_,?_,hf70.trans hm70,by rw [hf70]; exact hcpos,?_,hcalf,?_,?_,?_⟩
  · have h := hds.indices 59000 (by decide)
    have hg := hgN 59000 (by decide)
    simpa [f,rs,firstScaleState,gatherState,callResult,relocateState,
      NLAToomDFSController.jumpState,hg,hmc] using h
  · have h := hds.indices 59600 (by decide)
    have hg := hgN 59600 (by decide)
    simpa [f,rs,firstScaleState,gatherState,callResult,relocateState,
      NLAToomDFSController.jumpState,hg,hn 59600 (Or.inr (by decide)),hdest] using h
  · have h := hds.indices 59690 (by decide)
    simpa [f,rs,firstScaleState,callResult,relocateState,NLAToomDFSController.jumpState,hgz] using h
  · intro i hi
    rw [hf70]
    have h := hds.words i hi
    simpa only [f,rs,callResult,relocateState,NLAToomDFSController.jumpState,firstScaleState,
      hwg i hi] using h
  · intro a ha
    exact (hds.memory a ha).trans ((hgm a ha).trans (congrFun hm a))
  · intro i hi
    have h := hds.indices i (by omega)
    have hg := hgN i (by omega)
    simp only [rs,callResult,relocateState,NLAToomDFSController.jumpState,firstScaleState,Function.update_apply,if_neg (show i≠15 by omega),
      if_neg (show i≠16 by omega)] at h
    simp only [gatherState,Function.update_apply,if_neg (show i≠59690 by omega),
      if_neg (show i≠0 by omega),if_neg (show i≠16 by omega),if_neg (show i≠17 by omega),
      if_neg (show i≠20 by omega)] at hg
    exact h.trans (hg.trans (hn i (Or.inr (by omega))))
  · intro i hi
    have h := hds.registers i (by omega)
    have hg := hgr i (by omega)
    simp only [rs,callResult,relocateState,NLAToomDFSController.jumpState,firstScaleState,Function.update_apply,if_neg (show i≠8 by omega),
      if_neg (show i≠9 by omega)] at h
    exact h.trans (hg.trans (hmr i (Or.inr (by omega))))

end NLAVectorNormalizationFirst
end
