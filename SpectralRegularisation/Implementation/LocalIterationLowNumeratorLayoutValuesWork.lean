module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorSaveWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorLayoutMetadataWork

@[expose] public section

/-! Every concrete pointer and word count follows from the actual43
executed SSA setters, not an assumed allocation or initialization record. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorLayoutValues
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLALocalIterationLowNumeratorInitializationProgram NLALocalIterationLowNumeratorInitializationData
open NLALocalIterationLowNumeratorLayout NLALocalIterationLowNumeratorLayoutMetadata

theorem layout_saved {initial s : MachineState} (h : Saved initial s) :
    Saved initial (run layoutAssignments s) :=
  NLALocalIterationLowNumeratorSave.Saved.transfer h (layout_saved_index s)

theorem layout_counters {s : MachineState} {j q : ℕ} (h : Counters j q s) :
    Counters j q (run layoutAssignments s) :=
  NLALocalIterationLowNumeratorSave.Counters.transfer h (layout_counter_index s)

theorem layout_values {initial s : MachineState} (h : Saved initial s) :
    Layout (initial.indices 0) (initial.indices 1) (initial.indices 31) (run layoutAssignments s) := by
  let ready:=run layoutAssignments s
  let d:=initial.indices 0
  let r:=initial.indices 1
  let F:=initial.indices 31
  have hs : Saved initial ready:=layout_saved h
  have h119002 : ready.indices 119002=d*r := by
    have e:=layout_equations s (.mul 119002 119000 119001) (by simp [layoutAssignments])
    change ready.indices 119002=ready.indices 119000*ready.indices 119001 at e
    rw [hs.rows,hs.width] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119003 : ready.indices 119003=r*r := by
    have e:=layout_equations s (.mul 119003 119001 119001) (by simp [layoutAssignments])
    change ready.indices 119003=ready.indices 119001*ready.indices 119001 at e
    rw [hs.width] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119004 : ready.indices 119004=2*(d*r) := by
    have e:=layout_equations s (.mul 119004 119002 119095) (by simp [layoutAssignments])
    change ready.indices 119004=ready.indices 119002*ready.indices 119095 at e
    rw [h119002,hs.two] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119005 : ready.indices 119005=2*(r*r) := by
    have e:=layout_equations s (.mul 119005 119003 119095) (by simp [layoutAssignments])
    change ready.indices 119005=ready.indices 119003*ready.indices 119095 at e
    rw [h119003,hs.two] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119006 : ready.indices 119006=2*d := by
    have e:=layout_equations s (.mul 119006 119000 119095) (by simp [layoutAssignments])
    change ready.indices 119006=ready.indices 119000*ready.indices 119095 at e
    rw [hs.rows,hs.two] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119007 : ready.indices 119007=2*r := by
    have e:=layout_equations s (.mul 119007 119001 119095) (by simp [layoutAssignments])
    change ready.indices 119007=ready.indices 119001*ready.indices 119095 at e
    rw [hs.width,hs.two] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119008 : ready.indices 119008=4*d := by
    have e:=layout_equations s (.mul 119008 119000 119096) (by simp [layoutAssignments])
    change ready.indices 119008=ready.indices 119000*ready.indices 119096 at e
    rw [hs.rows,hs.four] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119011 : ready.indices 119011=F+2*(d*r) := by
    have e:=layout_equations s (.add 119011 119031 119004) (by simp [layoutAssignments])
    change ready.indices 119011=ready.indices 119031+ready.indices 119004 at e
    rw [hs.old_frontier,h119004] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119012 : ready.indices 119012=F+2*(d*r)+2*(r*r) := by
    have e:=layout_equations s (.add 119012 119011 119005) (by simp [layoutAssignments])
    change ready.indices 119012=ready.indices 119011+ready.indices 119005 at e
    rw [h119011,h119005] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119013 : ready.indices 119013=reserve d r F := by
    have e:=layout_equations s (.add 119013 119012 119001) (by simp [layoutAssignments])
    change ready.indices 119013=ready.indices 119012+ready.indices 119001 at e
    rw [h119012,hs.width] at e
    exact e.trans (by dsimp only [d,r,F,reserve] <;> ring)
  have h119014 : ready.indices 119014=reserve d r F+4*d := by
    have e:=layout_equations s (.add 119014 119013 119008) (by simp [layoutAssignments])
    change ready.indices 119014=ready.indices 119013+ready.indices 119008 at e
    rw [h119013,h119008] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119015 : ready.indices 119015=reserve d r F+4*d+2*r := by
    have e:=layout_equations s (.add 119015 119014 119007) (by simp [layoutAssignments])
    change ready.indices 119015=ready.indices 119014+ready.indices 119007 at e
    rw [h119014,h119007] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119020 : ready.indices 119020=basisStar d r F := by
    have e:=layout_equations s (.add 119020 119015 119099) (by simp [layoutAssignments])
    change ready.indices 119020=ready.indices 119015+ready.indices 119099 at e
    rw [h119015,hs.sixteen] at e
    exact e.trans (by dsimp only [d,r,F,basisStar] <;> ring)
  have h119021 : ready.indices 119021=coefficientStar d r F := by
    have e:=layout_equations s (.add 119021 119020 119004) (by simp [layoutAssignments])
    change ready.indices 119021=ready.indices 119020+ready.indices 119004 at e
    rw [h119020,h119004] at e
    exact e.trans (by dsimp only [d,r,F,coefficientStar] <;> ring)
  have h119022 : ready.indices 119022=norms d r F := by
    have e:=layout_equations s (.add 119022 119021 119005) (by simp [layoutAssignments])
    change ready.indices 119022=ready.indices 119021+ready.indices 119005 at e
    rw [h119021,h119005] at e
    exact e.trans (by dsimp only [d,r,F,norms] <;> ring)
  have h119023 : ready.indices 119023=input d r F := by
    have e:=layout_equations s (.add 119023 119022 119001) (by simp [layoutAssignments])
    change ready.indices 119023=ready.indices 119022+ready.indices 119001 at e
    rw [h119022,hs.width] at e
    exact e.trans (by dsimp only [d,r,F,input] <;> ring)
  have h119024 : ready.indices 119024=projection d r F := by
    have e:=layout_equations s (.add 119024 119023 119006) (by simp [layoutAssignments])
    change ready.indices 119024=ready.indices 119023+ready.indices 119006 at e
    rw [h119023,h119006] at e
    exact e.trans (by dsimp only [d,r,F,projection] <;> ring)
  have h119025 : ready.indices 119025=transposeBuffer d r F := by
    have e:=layout_equations s (.add 119025 119024 119007) (by simp [layoutAssignments])
    change ready.indices 119025=ready.indices 119024+ready.indices 119007 at e
    rw [h119024,h119007] at e
    exact e.trans (by dsimp only [d,r,F,transposeBuffer] <;> ring)
  have h119026 : ready.indices 119026=basisPlain d r F := by
    have e:=layout_equations s (.add 119026 119025 119007) (by simp [layoutAssignments])
    change ready.indices 119026=ready.indices 119025+ready.indices 119007 at e
    rw [h119025,h119007] at e
    exact e.trans (by dsimp only [d,r,F,basisPlain] <;> ring)
  have h119027 : ready.indices 119027=sumVector d r F := by
    have e:=layout_equations s (.add 119027 119026 119004) (by simp [layoutAssignments])
    change ready.indices 119027=ready.indices 119026+ready.indices 119004 at e
    rw [h119026,h119004] at e
    exact e.trans (by dsimp only [d,r,F,sumVector] <;> ring)
  have h119028 : ready.indices 119028=residual d r F := by
    have e:=layout_equations s (.add 119028 119027 119006) (by simp [layoutAssignments])
    change ready.indices 119028=ready.indices 119027+ready.indices 119006 at e
    rw [h119027,h119006] at e
    exact e.trans (by dsimp only [d,r,F,NLALocalIterationLowNumeratorLayout.residual] <;> ring)
  have h119029 : ready.indices 119029=normalized d r F := by
    have e:=layout_equations s (.add 119029 119028 119006) (by simp [layoutAssignments])
    change ready.indices 119029=ready.indices 119028+ready.indices 119006 at e
    rw [h119028,h119006] at e
    exact e.trans (by dsimp only [d,r,F,normalized] <;> ring)
  have h119030 : ready.indices 119030=normalizedStar d r F := by
    have e:=layout_equations s (.add 119030 119029 119006) (by simp [layoutAssignments])
    change ready.indices 119030=ready.indices 119029+ready.indices 119006 at e
    rw [h119029,h119006] at e
    exact e.trans (by dsimp only [d,r,F,normalizedStar] <;> ring)
  have h119032 : ready.indices 119032=coefficientTempStar d r F := by
    have e:=layout_equations s (.add 119032 119030 119006) (by simp [layoutAssignments])
    change ready.indices 119032=ready.indices 119030+ready.indices 119006 at e
    rw [h119030,h119006] at e
    exact e.trans (by dsimp only [d,r,F,coefficientTempStar] <;> ring)
  have h119033 : ready.indices 119033=squareAdjBuffer d r F := by
    have e:=layout_equations s (.add 119033 119032 119007) (by simp [layoutAssignments])
    change ready.indices 119033=ready.indices 119032+ready.indices 119007 at e
    rw [h119032,h119007] at e
    exact e.trans (by dsimp only [d,r,F,squareAdjBuffer] <;> ring)
  have h119034 : ready.indices 119034=coefficientPlain d r F := by
    have e:=layout_equations s (.add 119034 119033 119007) (by simp [layoutAssignments])
    change ready.indices 119034=ready.indices 119033+ready.indices 119007 at e
    rw [h119033,h119007] at e
    exact e.trans (by dsimp only [d,r,F,coefficientPlain] <;> ring)
  have h119035 : ready.indices 119035=compactBasisStar d r F := by
    have e:=layout_equations s (.add 119035 119034 119005) (by simp [layoutAssignments])
    change ready.indices 119035=ready.indices 119034+ready.indices 119005 at e
    rw [h119034,h119005] at e
    exact e.trans (by dsimp only [d,r,F,compactBasisStar] <;> ring)
  have h119036 : ready.indices 119036=compactCoefficients d r F := by
    have e:=layout_equations s (.add 119036 119035 119004) (by simp [layoutAssignments])
    change ready.indices 119036=ready.indices 119035+ready.indices 119004 at e
    rw [h119035,h119004] at e
    exact e.trans (by dsimp only [d,r,F,compactCoefficients] <;> ring)
  have h119037 : ready.indices 119037=compactNorms d r F := by
    have e:=layout_equations s (.add 119037 119036 119005) (by simp [layoutAssignments])
    change ready.indices 119037=ready.indices 119036+ready.indices 119005 at e
    rw [h119036,h119005] at e
    exact e.trans (by dsimp only [d,r,F,compactNorms] <;> ring)
  have h119017 : ready.indices 119017=compactNorms d r F+r := by
    have e:=layout_equations s (.add 119017 119037 119001) (by simp [layoutAssignments])
    change ready.indices 119017=ready.indices 119037+ready.indices 119001 at e
    rw [h119037,hs.width] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119038 : ready.indices 119038=finalAdjBuffer d r F := by
    have e:=layout_equations s (.add 119038 119017 119006) (by simp [layoutAssignments])
    change ready.indices 119038=ready.indices 119017+ready.indices 119006 at e
    rw [h119017,h119006] at e
    exact e.trans (by dsimp only [d,r,F,finalAdjBuffer] <;> ring)
  have h119040 : ready.indices 119040=finalBasis d r F := by
    have e:=layout_equations s (.add 119040 119038 119007) (by simp [layoutAssignments])
    change ready.indices 119040=ready.indices 119038+ready.indices 119007 at e
    rw [h119038,h119007] at e
    exact e.trans (by dsimp only [d,r,F,finalBasis] <;> ring)
  have h119041 : ready.indices 119041=workspaceEnd d r F := by
    have e:=layout_equations s (.add 119041 119040 119004) (by simp [layoutAssignments])
    change ready.indices 119041=ready.indices 119040+ready.indices 119004 at e
    rw [h119040,h119004] at e
    exact e.trans (by dsimp only [d,r,F,workspaceEnd] <;> ring)
  have h119042 : ready.indices 119042=12*(d*r) := by
    have e:=layout_equations s (.mul 119042 119002 119097) (by simp [layoutAssignments])
    change ready.indices 119042=ready.indices 119002*ready.indices 119097 at e
    rw [h119002,hs.twelve] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119043 : ready.indices 119043=12*(r*r) := by
    have e:=layout_equations s (.mul 119043 119003 119097) (by simp [layoutAssignments])
    change ready.indices 119043=ready.indices 119003*ready.indices 119097 at e
    rw [h119003,hs.twelve] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119044 : ready.indices 119044=20*d := by
    have e:=layout_equations s (.mul 119044 119000 119098) (by simp [layoutAssignments])
    change ready.indices 119044=ready.indices 119000*ready.indices 119098 at e
    rw [hs.rows,hs.twenty] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119046 : ready.indices 119046=16*r := by
    have e:=layout_equations s (.mul 119046 119001 119099) (by simp [layoutAssignments])
    change ready.indices 119046=ready.indices 119001*ready.indices 119099 at e
    rw [hs.width,hs.sixteen] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119047 : ready.indices 119047=F+12*(d*r) := by
    have e:=layout_equations s (.add 119047 119031 119042) (by simp [layoutAssignments])
    change ready.indices 119047=ready.indices 119031+ready.indices 119042 at e
    rw [hs.old_frontier,h119042] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119048 : ready.indices 119048=F+12*(d*r)+12*(r*r) := by
    have e:=layout_equations s (.add 119048 119047 119043) (by simp [layoutAssignments])
    change ready.indices 119048=ready.indices 119047+ready.indices 119043 at e
    rw [h119047,h119043] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119049 : ready.indices 119049=F+12*(d*r)+12*(r*r)+20*d := by
    have e:=layout_equations s (.add 119049 119048 119044) (by simp [layoutAssignments])
    change ready.indices 119049=ready.indices 119048+ready.indices 119044 at e
    rw [h119048,h119044] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119101 : ready.indices 119101=F+12*(d*r)+12*(r*r)+20*d+16*r := by
    have e:=layout_equations s (.add 119101 119049 119046) (by simp [layoutAssignments])
    change ready.indices 119101=ready.indices 119049+ready.indices 119046 at e
    rw [h119049,h119046] at e
    exact e.trans (by dsimp only [d,r,F] <;> ring)
  have h119039 : ready.indices 119039=F+arenaWords d r := by
    have e:=layout_equations s (.add 119039 119101 119100) (by simp [layoutAssignments])
    change ready.indices 119039=ready.indices 119101+ready.indices 119100 at e
    rw [h119101,hs.oneTwentyEight] at e
    exact e.trans (by dsimp only [d,r,F,arenaWords] <;> ring)
  have h119102 : ready.indices 119102=arenaWords d r := by
    have e:=layout_equations s (.sub 119102 119039 119031) (by simp [layoutAssignments])
    change ready.indices 119102=ready.indices 119039-ready.indices 119031 at e
    rw [h119039,hs.old_frontier] at e
    change ready.indices 119102=(F+arenaWords d r)-F at e
    simpa only [Nat.add_sub_cancel_left] using e
  exact ⟨h119002,
    h119003,
    h119004,
    h119005,
    h119006,
    h119007,
    h119008,
    h119013,
    h119020,
    h119021,
    h119022,
    h119023,
    h119024,
    h119025,
    h119026,
    h119027,
    h119028,
    h119029,
    h119030,
    h119032,
    h119033,
    h119034,
    h119035,
    h119036,
    h119037,
    h119038,
    h119040,
    h119041,
    h119039,
    h119102⟩

end NLALocalIterationLowNumeratorLayoutValues
end
