module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationGcdCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationData
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationSetup

structure Cache (NW NV wbase vbase B d pb nextArena : ℕ) (s : MachineState) : Prop
    extends Inputs NW NV wbase vbase B s where
  degreeValue : s.indices 27100=d
  trueCount : s.indices 27101=d+1
  monicBase : s.indices 27102=B
  powerBase : s.indices 27103=pb
  gcdArena : s.indices 27104=nextArena

theorem cache_of_frame (NW NV wbase vbase B d pb nextArena : ℕ) (s t : MachineState)
    (h : Cache NW NV wbase vbase B d pb nextArena s)
    (hFrame : ∀ i,27000 ≤ i → i ≤ 27104 → t.indices i=s.indices i) :
    Cache NW NV wbase vbase B d pb nextArena t := by
  exact ⟨inputs_of_frame _ _ _ _ _ s t h.toInputs (fun i hi hu=>hFrame i hi (by omega)),
    (hFrame 27100 (by decide) (by decide)).trans h.degreeValue,
    (hFrame 27101 (by decide) (by decide)).trans h.trueCount,
    (hFrame 27102 (by decide) (by decide)).trans h.monicBase,
    (hFrame 27103 (by decide) (by decide)).trans h.powerBase,
    (hFrame 27104 (by decide) (by decide)).trans h.gcdArena⟩

theorem gcd_setup_values (power NW NV wbase vbase B d pb nextArena : ℕ) (s : MachineState)
    (h : Inputs NW NV wbase vbase B s)
    (hd : s.indices 0=d) (hB : s.indices 18=B) (hCount : s.indices 19=d+1)
    (hp : s.indices 16=pb) (hf : s.indices 17=nextArena) :
    let t:=prepared power 2 3 gcdAssignments s
    Cache NW NV wbase vbase B d pb nextArena t ∧
      t.indices 2000=d+1 ∧ t.indices 2001=d ∧ t.indices 2002=B ∧
      t.indices 2003=pb ∧ t.indices 2004=nextArena := by
  obtain ⟨hN,hR,hMB,hPB,hA,hCD,hCQ,hCM,hCP,hCA⟩:=gcd_values d B pb nextArena {s with pc:=0} hd hB hCount hp hf
  have hArgs : Inputs NW NV wbase vbase B (prepared power 2 3 gcdAssignments s) :=
    inputs_of_frame _ _ _ _ _ s _ h (fun i hi hu=>prepared_index _ _ _ _ _ _
      (by simp [gcdAssignments,destination];omega))
  exact ⟨⟨hArgs,hCD,hCQ,hCM,hCP,hCA⟩,hN,hR,hMB,hPB,hA⟩

end NLABrentKungRawSaturationData
end
