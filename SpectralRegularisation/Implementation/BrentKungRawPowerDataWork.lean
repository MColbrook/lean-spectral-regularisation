module

public import SpectralRegularisation.Implementation.BrentKungRawPowerSetupWork
public import SpectralRegularisation.Implementation.BrentKungRawPowerGeometryWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawPowerData
open DeterministicSpectralRegularisation NLANaturalIndexCode
 NLABrentKungRawPowerProgram NLABrentKungRawPowerSetup NLABrentKungRawPowerGeometry

structure Inputs (NW NV wbase vbase B : ℕ) (s : MachineState) : Prop where
 modulusCount : s.indices 23000=NW
 baseCount : s.indices 23001=NV
 modulusSource : s.indices 23002=wbase
 baseSource : s.indices 23003=vbase
 arena : s.indices 23004=B

structure Cache (radix NW NV wbase vbase e B : ℕ) (s : MachineState) : Prop
 extends Inputs NW NV wbase vbase B s where
 copiedEnd : s.indices 23102=residueBase NW B
 degreeValue : s.indices 23103=e
 trueCount : s.indices 23104=e+1
 nodeBase : s.indices 23105=nodeArena NW e B
 capacity : s.indices 23106=NW+NV+1
 powerBase : s.indices 23108=powerArena radix NW NV e B
 workEnd : s.indices 23110=workspaceEnd radix NW NV e B

theorem inputs_of_frame (NW NV wbase vbase B : ℕ) (s t : MachineState)
 (h : Inputs NW NV wbase vbase B s)
 (hFrame : ∀ r,23000≤r → r≤23004 → t.indices r=s.indices r) :
 Inputs NW NV wbase vbase B t := by
 exact ⟨(hFrame 23000 (by decide) (by decide)).trans h.modulusCount,
   (hFrame 23001 (by decide) (by decide)).trans h.baseCount,
   (hFrame 23002 (by decide) (by decide)).trans h.modulusSource,
   (hFrame 23003 (by decide) (by decide)).trans h.baseSource,
   (hFrame 23004 (by decide) (by decide)).trans h.arena⟩

theorem cache_of_frame (radix NW NV wbase vbase e B : ℕ) (s t : MachineState)
 (h : Cache radix NW NV wbase vbase e B s)
 (hFrame : ∀ r,23000≤r → r≤23110 → t.indices r=s.indices r) :
 Cache radix NW NV wbase vbase e B t := by
 exact ⟨inputs_of_frame _ _ _ _ _ s t h.toInputs (fun r hlo hhi => hFrame r hlo (by omega)),
   (hFrame 23102 (by decide) (by decide)).trans h.copiedEnd,
   (hFrame 23103 (by decide) (by decide)).trans h.degreeValue,
   (hFrame 23104 (by decide) (by decide)).trans h.trueCount,
   (hFrame 23105 (by decide) (by decide)).trans h.nodeBase,
   (hFrame 23106 (by decide) (by decide)).trans h.capacity,
   (hFrame 23108 (by decide) (by decide)).trans h.powerBase,
   (hFrame 23110 (by decide) (by decide)).trans h.workEnd⟩

theorem prepared_inputs (radix stage next NW NV wbase vbase B : ℕ) (args : List Assignment)
 (s : MachineState) (h : Inputs NW NV wbase vbase B s)
 (hOut : ∀ r,23000≤r → r≤23004 → ∀ a∈args,r≠destination a) :
 Inputs NW NV wbase vbase B (prepared radix stage next args s) := by
 apply inputs_of_frame _ _ _ _ _ s _ h
 intro r hlo hhi
 exact prepared_index _ _ _ _ _ _ (hOut r hlo hhi)

theorem prepared_cache (radix stage next NW NV wbase vbase e B : ℕ) (args : List Assignment)
 (s : MachineState) (h : Cache radix NW NV wbase vbase e B s)
 (hOut : ∀ r,23000≤r → r≤23110 → ∀ a∈args,r≠destination a) :
 Cache radix NW NV wbase vbase e B (prepared radix stage next args s) := by
 apply cache_of_frame _ _ _ _ _ _ _ s _ h
 intro r hlo hhi
 exact prepared_index _ _ _ _ _ _ (hOut r hlo hhi)

end NLABrentKungRawPowerData
