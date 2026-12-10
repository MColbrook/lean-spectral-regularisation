module

public import SpectralRegularisation.Implementation.BrentKungRawModularProductSetupWork
public import SpectralRegularisation.Implementation.BrentKungRawModularProductGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawModularProductData
open DeterministicSpectralRegularisation NLANaturalIndexCode
 NLABrentKungRawModularProductProgram NLABrentKungRawModularProductSetup
 NLABrentKungRawModularProductGeometry

structure Inputs (e NP NQ a b m B : ℕ) (s : MachineState) : Prop where
 degreeValue : s.indices 24000=e
 leftCount : s.indices 24001=NP
 rightCount : s.indices 24002=NQ
 leftSource : s.indices 24003=a
 rightSource : s.indices 24004=b
 modulusSource : s.indices 24005=m
 arena : s.indices 24006=B

structure Cache (radix e NP NQ a b m B : ℕ) (s : MachineState) : Prop
 extends Inputs e NP NQ a b m B s where
 right : s.indices 24104=rightBase e B
 node : s.indices 24105=nodeArena e B
 trueCount : s.indices 24106=e+1
 capacityValue : s.indices 24107=capacity NP NQ e
 product : s.indices 24109=productArena radix NP NQ e B
 workEnd : s.indices 24110=workspaceEnd radix NP NQ e B

theorem inputs_of_frame (e NP NQ a b m B : ℕ) (s t : MachineState)
 (h : Inputs e NP NQ a b m B s)
 (hFrame : ∀ r,24000≤r → r≤24006 → t.indices r=s.indices r) :
 Inputs e NP NQ a b m B t := by
 exact ⟨(hFrame 24000 (by decide) (by decide)).trans h.degreeValue,
   (hFrame 24001 (by decide) (by decide)).trans h.leftCount,
   (hFrame 24002 (by decide) (by decide)).trans h.rightCount,
   (hFrame 24003 (by decide) (by decide)).trans h.leftSource,
   (hFrame 24004 (by decide) (by decide)).trans h.rightSource,
   (hFrame 24005 (by decide) (by decide)).trans h.modulusSource,
   (hFrame 24006 (by decide) (by decide)).trans h.arena⟩

theorem cache_of_frame (radix e NP NQ a b m B : ℕ) (s t : MachineState)
 (h : Cache radix e NP NQ a b m B s)
 (hFrame : ∀ r,24000≤r → r≤24110 → t.indices r=s.indices r) :
 Cache radix e NP NQ a b m B t := by
 exact ⟨inputs_of_frame _ _ _ _ _ _ _ s t h.toInputs (fun r hlo hhi => hFrame r hlo (by omega)),
   (hFrame 24104 (by decide) (by decide)).trans h.right,
   (hFrame 24105 (by decide) (by decide)).trans h.node,
   (hFrame 24106 (by decide) (by decide)).trans h.trueCount,
   (hFrame 24107 (by decide) (by decide)).trans h.capacityValue,
   (hFrame 24109 (by decide) (by decide)).trans h.product,
   (hFrame 24110 (by decide) (by decide)).trans h.workEnd⟩

theorem prepared_inputs (radix stage next e NP NQ a b m B : ℕ) (args : List Assignment)
 (s : MachineState) (h : Inputs e NP NQ a b m B s)
 (hOut : ∀ r,24000≤r → r≤24006 → ∀ x∈args,r≠destination x) :
 Inputs e NP NQ a b m B (prepared radix stage next args s) := by
 apply inputs_of_frame _ _ _ _ _ _ _ s _ h
 intro r hlo hhi
 exact prepared_index _ _ _ _ _ _ (hOut r hlo hhi)

theorem prepared_cache (radix stage next e NP NQ a b m B : ℕ) (args : List Assignment)
 (s : MachineState) (h : Cache radix e NP NQ a b m B s)
 (hOut : ∀ r,24000≤r → r≤24110 → ∀ x∈args,r≠destination x) :
 Cache radix e NP NQ a b m B (prepared radix stage next args s) := by
 apply cache_of_frame radix e NP NQ a b m B s _ h
 intro r hlo hhi
 exact prepared_index _ _ _ _ _ _ (hOut r hlo hhi)

end NLABrentKungRawModularProductData
