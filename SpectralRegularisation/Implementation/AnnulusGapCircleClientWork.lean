module

/- An actual gap scan returns either a concrete exhausted-search certificate
   or its computed midpoint circle, root count and rational relative margin.
   Endpoint arrays/ordinary g,h,psi words are explicit inputs at this boundary. -/
public import SpectralRegularisation.Implementation.AnnulusGapCircleExecutionWork
public import SpectralRegularisation.Implementation.AnnulusGapGeometryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapCircleClient
open DeterministicSpectralRegularisation NLAAnnulusGapScanData NLAAnnulusGapCircleProgram
  NLAAnnulusGapCircleExecution NLAAnnulusGapGeometry NLAAnnulusNumerics NLAAnnulusQueryNumerics

theorem prefix_count_equiv (m k : ℕ) (hkm : k≤m) (r : Fin m → ℝ) (radius : ℝ)
    (hIff : ∀ i : Fin m,r i<radius ↔ i.val<k) :
    Nonempty ({i : Fin m // r i<radius} ≃ Fin k) := by
  refine ⟨{
    toFun:=fun i => ⟨i.val.val,(hIff i.val).mp i.property⟩
    invFun:=fun j => ⟨⟨j.val,j.isLt.trans_le hkm⟩,(hIff _).mpr j.isLt⟩
    left_inv:=?_
    right_inv:=?_}⟩
  · intro i
    apply Subtype.ext
    apply Fin.ext
    rfl
  · intro j
    apply Fin.ext
    rfl

theorem circleProgram_enclosed (m g h left right : ℕ) (hm : 2 ≤ m)
    (hg : 1≤g) (hgh : g≤h) (hhm : h<m)
    (r L U : Fin m → ℝ) (hMonoL : Monotone L) (hMonoU : Monotone U)
    (hLower : ∀ i,L i≤r i) (hUpper : ∀ i,r i≤U i)
    (hPositive : ∀ i,0<U i) (cap : ℝ) (hCap : ∀ i,L i≤cap)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs g h left right (psi m) initial)
    (hLWords : ∀ i : Fin m,initial.memory (left+i.val)=L i)
    (hUWords : ∀ i : Fin m,initial.memory (right+i.val)=U i) :
    ∃ ticks final,execute circleProgram ticks initial=some final ∧ Halted circleProgram final ∧
      final.pc=19 ∧ ticks≤9*(h+1-g)+10 ∧ final.memory=initial.memory ∧
      (∀ i,i≤2 ∨ 20 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,4 ≤ i → final.registers i=initial.registers i) ∧
      ((final.indices 3=0 ∧ final.indices 4=h+1 ∧
        ∀ t,g≤t → t≤h → initial.memory (left+t) < initial.memory (right+(t-1))*psi m) ∨
       ∃ k,g≤k ∧ k≤h ∧ final.indices 3=1 ∧ final.indices 4=k ∧
        0<final.registers 2 ∧ final.registers 2<cap ∧
        (∀ i : Fin m,i.val<k → r i≤(1-separationFraction m)*final.registers 2) ∧
        (∀ i : Fin m,k ≤ i.val → (1+separationFraction m)*final.registers 2≤r i) ∧
        (∀ i : Fin m,r i<final.registers 2 ↔ i.val<k) ∧
        Nonempty ({i : Fin m // r i<final.registers 2} ≃ Fin k)) := by
  obtain ⟨ticks,middle,final,hExec,hHalt,hPc,hClock,hDone,hMemory,hIndices,hValue,hKeep,hReals,hNats⟩ :=
    circleProgram_correct g h left right (psi m) (by omega) initial hpc hInput
  refine ⟨ticks,final,hExec,hHalt,hPc,hClock,hMemory,hNats,hReals,?_⟩
  rcases hDone.result with hNone|hFound
  · left
    refine ⟨?_,?_,?_⟩
    · simpa only [hIndices] using hNone.1
    · simpa only [hIndices] using hNone.2
    · intro t hLo hHi
      exact hDone.previous t hLo (by rw [hNone.2];omega)
  · right
    let k := middle.indices 4
    have hgk : g≤k := hDone.cursorLower
    have hkh : k≤h := hFound.2.1
    have hkm : k<m := hkh.trans_lt hhm
    let prev : Fin m := ⟨k-1,by omega⟩
    let cut : Fin m := ⟨k,hkm⟩
    have hGap : U prev*psi m≤L cut := by
      rw [←hUWords prev,←hLWords cut]
      exact hFound.2.2.1
    have hUpperWord : middle.registers 0=U prev := hFound.2.2.2.1.trans (hUWords prev)
    have hLowerWord : middle.registers 1=L cut := hFound.2.2.2.2.trans (hLWords cut)
    have hVal : final.registers 2=(U prev+L cut)/2 := by rw [hValue,hUpperWord,hLowerWord]
    obtain ⟨hPos,hUR,hRL,hInner,hOuter⟩ := gap_midpoint_margins m hm (U prev) (L cut)
      (hPositive prev) (by simpa only [mul_comm] using hGap)
    rw [←hVal] at hPos hUR hRL hInner hOuter
    have hSigmaR : 0<separationFraction m*final.registers 2 :=
      mul_pos (separationFraction_positive m hm) hPos
    have hStrictInner : (1-separationFraction m)*final.registers 2<final.registers 2 := by
      nlinarith only [hSigmaR]
    have hStrictOuter : final.registers 2<(1+separationFraction m)*final.registers 2 := by
      nlinarith only [hSigmaR]
    obtain ⟨hIn,hOut,hIff⟩ := enclosed_gap_split m k (by omega) hkm r L U hMonoL hMonoU
      hLower hUpper (final.registers 2) ((1-separationFraction m)*final.registers 2)
      ((1+separationFraction m)*final.registers 2) hInner hOuter hStrictInner hStrictOuter
    exact ⟨k,hgk,hkh,by simpa only [hIndices] using hFound.1,
      by simpa only [hIndices,k],hPos,hRL.trans_le (hCap cut),hIn,hOut,hIff,
      prefix_count_equiv m k hkm.le r (final.registers 2) hIff⟩

end NLAAnnulusGapCircleClient
end
