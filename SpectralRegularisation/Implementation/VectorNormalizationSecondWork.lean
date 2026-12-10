module

public import SpectralRegularisation.Implementation.VectorNormalizationStateWork
public import SpectralRegularisation.Implementation.VectorNormalizationAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorNormalizationSecond
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAVectorNormalizationProgram NLAVectorNormalizationState
open NLAVectorNormalizationAlgebra NLAVectorSquaredSumProgram

structure Result (count destination : ℕ) (initial final : MachineState) : Prop where
  pc : final.pc = address 12
  countWord : final.indices 59000 = count
  destinationWord : final.indices 59600 = destination
  selected_preserved : final.registers 70 = initial.registers 70
  estimate_positive : 0 < final.registers 78
  words : ∀ i < count, readComplex final.memory destination i =
    readComplex initial.memory destination i/(final.registers 78:ℂ)
  squared_window : (64/81:ℝ) ≤ value count 1 destination final.memory ∧
    value count 1 destination final.memory ≤ 1
  memory : ∀ a, a < destination ∨ destination+2*count ≤ a →
    final.memory a = initial.memory a
  indices : ∀ i, 59700 ≤ i → final.indices i = initial.indices i
  reals : ∀ i, 79 ≤ i → final.registers i = initial.registers i

theorem second_execute (count destination : ℕ) (initial : MachineState)
    (hp : initial.pc = address 5) (hc : initial.indices 59000 = count)
    (hdest : initial.indices 59600 = destination) (hz : initial.indices 59690 = 0)
    (hl : 1 ≤ value count 1 destination initial.memory)
    (hu : value count 1 destination initial.memory ≤ 2*(count:ℝ)) :
    ∃ ticks final, execute normalizationProgram ticks initial = some final ∧
      ticks ≤ 36*count+64 ∧ Result count destination initial final := by
  let rs := callResult 5 6 (sumState initial)
  have es : execute normalizationProgram 3 initial = some rs :=
    execute_call 5 6 _ (by decide) rfl initial _ hp 2
      (sumSetup_execution initial hz).1 (sumSetup_execution initial hz).2
  have hsInput : NLAVectorSquaredSumData.Inputs count destination 1 {rs with pc:=0} := by
    constructor <;> simp [rs,sumState,callResult,relocateState,NLAToomDFSController.jumpState,hc,hdest]
  obtain ⟨sr,hes,hhs,hps,hds⟩ := NLAVectorSquaredSumLoop.squaredSumProgram_correct
    count destination 1 {rs with pc:=0} rfl hsInput
  let s := callResult 6 7 sr
  have ess : execute normalizationProgram (10*count+8) rs = some s := by
    have h := execute_call 6 7 _ (by decide) rfl rs sr rfl (7+10*count) hes hhs
    have ht : (7+10*count)+1 = 10*count+8 := by omega
    rw [ht] at h
    exact h
  have sm : s.memory = initial.memory := hds.memory
  have s64 : s.registers 64 = value count 1 destination initial.memory := hds.sum
  have sn (i : ℕ) (hi : 59700 ≤ i ∨ i=59000 ∨ i=59600 ∨ i=59690) :
      s.indices i = initial.indices i := by
    have h := hds.indices i (by omega)
    simpa [s,rs,sumState,callResult,relocateState,NLAToomDFSController.jumpState,
      show i≠59001 by omega,show i≠59002 by omega] using h
  have ssr (i : ℕ) (hi : 67 ≤ i) : s.registers i = initial.registers i := hds.reals i (Or.inr hi)
  let rn := callResult 7 8 (normState s)
  have en : execute normalizationProgram 2 s = some rn :=
    execute_call 7 8 _ (by decide) rfl s _ rfl 1
      (normSetup_execution s).1 (normSetup_execution s).2
  have rn0 : rn.registers 0 = value count 1 destination initial.memory := by
    simpa [rn,normState,callResult,relocateState,NLAToomDFSController.jumpState] using s64
  have hwindow := dimension_window count _ hl hu
  obtain ⟨tn,dr,hen,hhn,hpn,hcn,hdn⟩ := NLARootDyadicNormEstimate.normProgram_correct
    (count+1) {rn with pc:=0} rfl (by simpa [rn0] using hwindow.1)
      (by simpa [rn0] using hwindow.2.1) (by simpa [rn0] using hwindow.2.2)
  let d := callResult 8 9 dr
  have enn : execute normalizationProgram (tn+1) rn = some d :=
    execute_call 8 9 _ (by decide) rfl rn dr rfl tn hen hhn
  have d0 : d.registers 0 = value count 1 destination initial.memory :=
    hdn.input_preserved.trans rn0
  have dm : d.memory = initial.memory := hdn.memory_preserved.trans sm
  have dn : d.indices = s.indices := hdn.indices_preserved
  have dreal (i : ℕ) (hi : 8 ≤ i) : d.registers i = s.registers i := by
    have h := hdn.real_frame i hi
    simpa [d,rn,normState,callResult,relocateState,NLAToomDFSController.jumpState,
      show i≠0 by omega] using h
  have db : d.registers 0 ≤ (d.registers 1)^2 ∧ (d.registers 1)^2 ≤ 4*d.registers 0 := by
    have h := hdn.bounds
    rw [hdn.square] at h
    change dr.registers 0 ≤ (dr.registers 1)^2 ∧ (dr.registers 1)^2 ≤ 4*dr.registers 0
    rw [hdn.input_preserved]
    exact h
  obtain ⟨br,heb,hhb,hpb,hdb⟩ := NLANormBisectionRoot.bisectionProgram_correct
    {d with pc:=0} rfl (by rw [d0]; exact hwindow.1) hdn.scale_positive db.1 db.2
  let b := callResult 9 10 br
  have eb : execute normalizationProgram 19 d = some b :=
    execute_call 9 10 _ (by decide) rfl d br rfl 18 heb hhb
  have bm : b.memory = initial.memory := hdb.memory_preserved.trans dm
  have bn : b.indices = s.indices := hdb.indices_preserved.trans dn
  have breal (i : ℕ) (hi : 8 ≤ i) : b.registers i = s.registers i :=
    (hdb.real_frame i hi).trans (dreal i hi)
  have bz : b.indices 59690 = 0 := by
    rw [congrFun bn 59690,sn 59690 (Or.inr (Or.inr (Or.inr rfl))),hz]
  let rf := callResult 10 11 (finalScaleState b)
  have ef : execute normalizationProgram 6 b = some rf :=
    execute_call 10 11 _ (by decide) rfl b _ rfl 5
      (finalScaleSetup_execution b bz).1 (finalScaleSetup_execution b bz).2
  have rfBase : rf.indices 15 = destination := by
    simp [rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,
      congrFun bn 59600,sn 59600 (Or.inr (Or.inr (Or.inl rfl))),hdest]
  have rfCount : rf.indices 16 = count := by
    simp [rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,
      congrFun bn 59000,sn 59000 (Or.inr (Or.inl rfl)),hc]
  have rfScalar : leadingValue rf = (b.registers 1:ℂ) := by
    apply Complex.ext <;>
      simp [leadingValue,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState]
  have be : 0 < b.registers 1 := hdb.estimate_positive
  obtain ⟨fr,hef,hhf,hpf,hdf⟩ := NLAVectorRawScale.scaleProgram_correct count destination
    (b.registers 1:ℂ) {rf with pc:=0} rfl rfBase rfCount rfScalar
      (Or.inr (by exact_mod_cast ne_of_gt be))
  let f := callResult 11 12 fr
  have eff : execute normalizationProgram (18*count+8) rf = some f := by
    simpa using execute_call 11 12 _ (by decide) rfl rf fr rfl (18*count+7) hef hhf
  have f78 : f.registers 78 = b.registers 1 := by
    have h := hdf.registers 78 (by decide)
    simpa [f,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState] using h
  have f70 : f.registers 70 = initial.registers 70 := by
    have h := hdf.registers 70 (by decide)
    simpa [f,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,
      breal 70 (by decide),ssr 70 (by decide)] using h
  have hfv : value count 1 destination f.memory =
      value count 1 destination initial.memory/(b.registers 1)^2 := by
    have h := scale_value count destination (b.registers 1) {rf with pc:=0} fr (ne_of_gt be) hdf
    simpa only [f,rf,callResult,relocateState,NLAToomDFSController.jumpState,finalScaleState,bm] using h
  have hbSquare : value count 1 destination initial.memory ≤ (b.registers 1)^2 ∧
      (b.registers 1)^2 ≤ (81/64:ℝ)*value count 1 destination initial.memory := by
    have h := hdb.squared_bounds
    rw [hdb.square] at h
    simpa only [b,callResult,relocateState,NLAToomDFSController.jumpState,d0] using h
  have e0 := NLAScalarTrialSelector.execute_trans normalizationProgram 3 (10*count+8)
    initial rs s es ess
  have e1 := NLAScalarTrialSelector.execute_trans normalizationProgram (3+(10*count+8)) 2
    initial s rn e0 en
  have e2 := NLAScalarTrialSelector.execute_trans normalizationProgram (3+(10*count+8)+2) (tn+1)
    initial rn d e1 enn
  have e3 := NLAScalarTrialSelector.execute_trans normalizationProgram (3+(10*count+8)+2+(tn+1)) 19
    initial d b e2 eb
  have e4 := NLAScalarTrialSelector.execute_trans normalizationProgram (3+(10*count+8)+2+(tn+1)+19) 6
    initial b rf e3 ef
  have e5 := NLAScalarTrialSelector.execute_trans normalizationProgram
    (3+(10*count+8)+2+(tn+1)+19+6) (18*count+8) initial rf f e4 eff
  refine ⟨3+(10*count+8)+2+(tn+1)+19+6+(18*count+8),f,e5,by omega,?_⟩
  refine ⟨rfl,?_,?_,f70,by rw [f78]; exact be,?_,?_,?_,?_,?_⟩
  · have h := hdf.indices 59000 (by decide)
    simpa [f,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,
      congrFun bn 59000,sn 59000 (Or.inr (Or.inl rfl)),hc] using h
  · have h := hdf.indices 59600 (by decide)
    simpa [f,rf,finalScaleState,callResult,relocateState,NLAToomDFSController.jumpState,
      congrFun bn 59600,sn 59600 (Or.inr (Or.inr (Or.inl rfl))),hdest] using h
  · intro i hi
    rw [f78]
    have h := hdf.words i hi
    simpa only [f,rf,callResult,relocateState,NLAToomDFSController.jumpState,finalScaleState,bm] using h
  · rw [hfv]
    exact refine_square_window _ _ hwindow.1 be hbSquare.1 hbSquare.2
  · intro a ha
    exact (hdf.memory a ha).trans (congrFun bm a)
  · intro i hi
    have h := hdf.indices i (by omega)
    simp only [rf,callResult,relocateState,NLAToomDFSController.jumpState,finalScaleState,
      Function.update_apply,ite_eq_right (show i≠15 by omega),
      ite_eq_right (show i≠16 by omega)] at h
    exact h.trans ((congrFun bn i).trans (sn i (Or.inl hi)))
  · intro i hi
    have h := hdf.registers i (by omega)
    simp only [rf,callResult,relocateState,NLAToomDFSController.jumpState,finalScaleState,
      Function.update_apply,ite_eq_right (show i≠78 by omega),
      ite_eq_right (show i≠8 by omega),ite_eq_right (show i≠9 by omega)] at h
    exact h.trans ((breal i (by omega)).trans (ssr i (by omega)))

end NLAVectorNormalizationSecond
end
