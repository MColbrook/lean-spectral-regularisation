module

public import SpectralRegularisation.Implementation.BrentKungLaurentRowCallsWork
public import SpectralRegularisation.Implementation.BrentKungLaurentPreparationRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentRowData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLABrentKungLaurentRowProgram NLABrentKungLaurentRowSetup

structure Inputs (e qbase mbase dbase inverse P output B : ℕ) (s : MachineState) : Prop where
  degree : s.indices 2900=e
  qSource : s.indices 2901=qbase
  modulus : s.indices 2902=mbase
  derivative : s.indices 2903=dbase
  inverseSource : s.indices 2904=inverse
  capacityValue : s.indices 2905=P
  outputBase : s.indices 2906=output
  workspace : s.indices 2907=B

structure Data (radix e qbase mbase dbase inverse P output B : ℕ) (s : MachineState) : Prop
    extends Inputs e qbase mbase dbase inverse P output B s, Cache radix e P B s

theorem Inputs.transfer (e qbase mbase dbase inverse P output B : ℕ) {s t : MachineState}
    (h : Inputs e qbase mbase dbase inverse P output B s)
    (hFrame : ∀ r,2900≤r → t.indices r=s.indices r) :
    Inputs e qbase mbase dbase inverse P output B t :=
  ⟨(hFrame 2900 (by decide)).trans h.degree,(hFrame 2901 (by decide)).trans h.qSource,
    (hFrame 2902 (by decide)).trans h.modulus,(hFrame 2903 (by decide)).trans h.derivative,
    (hFrame 2904 (by decide)).trans h.inverseSource,(hFrame 2905 (by decide)).trans h.capacityValue,
    (hFrame 2906 (by decide)).trans h.outputBase,(hFrame 2907 (by decide)).trans h.workspace⟩

theorem Data.transfer (radix e qbase mbase dbase inverse P output B : ℕ) {s t : MachineState}
    (h : Data radix e qbase mbase dbase inverse P output B s)
    (hFrame : ∀ r,2900≤r → t.indices r=s.indices r) :
    Data radix e qbase mbase dbase inverse P output B t :=
  ⟨h.toInputs.transfer _ _ _ _ _ _ _ _ hFrame,h.toCache.transfer _ _ _ _ hFrame⟩

theorem Data.prepared (radix b e qbase mbase dbase inverse P output B : ℕ)
    (args : List Assignment) (s : MachineState)
    (h : Data radix e qbase mbase dbase inverse P output B s)
    (hBound : ∀ a∈args,destination a<2900) :
    Data radix e qbase mbase dbase inverse P output B (prepared radix b args s) := by
  apply h.transfer
  intro r hr
  apply prepared_index
  intro a ha
  have hA := hBound a ha
  omega

theorem initial_data (radix e qbase mbase dbase inverse P output B : ℕ)
    (s : MachineState) (h : Inputs e qbase mbase dbase inverse P output B s) :
    Data radix e qbase mbase dbase inverse P output B (prepared radix 0 (initialAssignments radix) s) := by
  obtain ⟨hE,hD,hQ,hM,hOut,hWork,hModular,hReverse,hPad,hProduct,hScratch,hEnd⟩ :=
    initial_values radix {s with pc := 0}
  have hRaw (r : ℕ) (hLo : 2900≤r) (hHi : r≤2907) :
      (prepared radix 0 (initialAssignments radix) s).indices r=s.indices r := by
    apply prepared_index
    simp [initialAssignments,destination]
    omega
  have hInputs : Inputs e qbase mbase dbase inverse P output B
      (prepared radix 0 (initialAssignments radix) s) :=
    ⟨(hRaw 2900 (by decide) (by decide)).trans h.degree,
      (hRaw 2901 (by decide) (by decide)).trans h.qSource,
      (hRaw 2902 (by decide) (by decide)).trans h.modulus,
      (hRaw 2903 (by decide) (by decide)).trans h.derivative,
      (hRaw 2904 (by decide) (by decide)).trans h.inverseSource,
      (hRaw 2905 (by decide) (by decide)).trans h.capacityValue,
      (hRaw 2906 (by decide) (by decide)).trans h.outputBase,
      (hRaw 2907 (by decide) (by decide)).trans h.workspace⟩
  refine ⟨hInputs,?_,?_,?_,?_,?_,?_⟩
  · change (run (initialAssignments radix) {s with pc := 0}).indices 2924=modularWorkspace e B
    rw [hModular,h.degree,h.workspace]
  · change (run (initialAssignments radix) {s with pc := 0}).indices 2925=reversedBase radix e B
    rw [hReverse,h.degree,h.workspace]
  · change (run (initialAssignments radix) {s with pc := 0}).indices 2926=paddedBase radix e B
    rw [hPad,h.degree,h.workspace]
  · change (run (initialAssignments radix) {s with pc := 0}).indices 2927=productBase radix e P B
    rw [hProduct,h.degree,h.capacityValue,h.workspace]
  · change (run (initialAssignments radix) {s with pc := 0}).indices 2930=productBase radix e P B+4*P
    rw [hScratch,h.degree,h.capacityValue,h.workspace]
  · change (run (initialAssignments radix) {s with pc := 0}).indices 2940=workspaceEnd radix e P B
    rw [hEnd,h.degree,h.capacityValue,h.workspace]

def inversePolynomial (e : ℕ) (M : Polynomial ℂ) : Polynomial ℂ :=
  NLANewtonReciprocal.inverseApprox M.reverse (Nat.clog 2 (e+1))

theorem inversePolynomial_support (e : ℕ) (M : Polynomial ℂ) :
    (inversePolynomial e M).degree<
      (NLABrentKungLaurentPreparationProgram.capacity e : WithBot ℕ) := by
  simpa only [inversePolynomial,NLABrentKungLaurentPreparationProgram.capacity,
    NLATruncatedReciprocalMachine.workCapacity,Nat.max_self] using
    NLANewtonReciprocal.inverseApprox_degree M.reverse (Nat.clog 2 (e+1))

end NLABrentKungLaurentRowData
