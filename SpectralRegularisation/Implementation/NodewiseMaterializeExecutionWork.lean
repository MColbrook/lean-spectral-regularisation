module

public import SpectralRegularisation.Implementation.NodewiseMaterializeGeometryWork

@[expose] public section

noncomputable section
namespace NLANodewiseMaterializeExecution
open DeterministicSpectralRegularisation NLANodewiseQuotient
  NLANodewiseMaterializeProgram NLANodewiseMaterializeGeometry

def columnFold : ℕ → MachineState → MachineState
  | 0,s => {s with pc := 42}
  | r+1,s => columnFold r (advanceColumn (bodyResult s))

def rowFold (side : ℕ) : ℕ → MachineState → MachineState
  | 0,s => {s with pc := 43}
  | r+1,s => rowFold side r (advanceRow (columnFold side (resetColumn s)))

theorem fixedIndices_trans (s t u : MachineState) (h : fixedIndices s t)
    (h' : fixedIndices t u) : fixedIndices s u :=
  ⟨h'.1.trans h.1,h'.2.1.trans h.2.1,h'.2.2.1.trans h.2.2.1,
    h'.2.2.2.1.trans h.2.2.2.1,h'.2.2.2.2.trans h.2.2.2.2⟩

theorem columnFold_execution (side remaining : ℕ) (s : MachineState)
    (hpc : s.pc = 5) (hSide : s.indices 0 = side) (hOne : s.indices 1 = 1)
    (hTwo : s.indices 7 = 2) (hRow : s.indices 4 < side)
    (hRemaining : s.indices 5+remaining = side) (hSep : separated s) (hApart : nodesApart s) :
    ∃ ticks, execute materializeProgram ticks s = some (columnFold remaining s) ∧
      ticks ≤ 37*remaining+1 ∧ (columnFold remaining s).pc = 42 ∧
      (columnFold remaining s).indices 5 = side ∧
      (columnFold remaining s).indices 4 = s.indices 4 ∧
      (columnFold remaining s).indices 1 = 1 ∧ (columnFold remaining s).indices 7 = 2 ∧
      fixedIndices s (columnFold remaining s) ∧ separated (columnFold remaining s) ∧
      nodesApart (columnFold remaining s) ∧
      (∀ a, ¬outputWord s a → (columnFold remaining s).memory a = s.memory a) ∧
      (∀ i, 24 ≤ i → (columnFold remaining s).indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → (columnFold remaining s).registers i = s.registers i) := by
  induction remaining generalizing s with
  | zero =>
      have hNot : ¬s.indices 5 < s.indices 0 := by omega
      refine ⟨1,?_,by decide,rfl,by simpa only [columnFold,Nat.add_zero] using hRemaining,
        rfl,hOne,hTwo,?_,hSep,hApart,?_,?_,?_⟩
      · simp [execute,step,materializeProgram,embedProgram,entryCode,suffix,quotientProgram,hpc,hNot,columnFold]
      · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      · intro a ha;rfl
      · intro i hi;rfl
      · intro i hi;rfl
  | succ remaining ih =>
      have hLess : s.indices 5 < s.indices 0 := by omega
      have hRow' : s.indices 4 < s.indices 0 := by omega
      have hGuard : execute materializeProgram 1 s = some {s with pc := 6} := by
        simp [execute,step,materializeProgram,embedProgram,entryCode,suffix,quotientProgram,hpc,hLess]
      have hBody := body_execute {s with pc := 6} rfl (by
        simpa [hTwo,Nat.mul_comm] using hApart (s.indices 4) hRow' (s.indices 5) hLess)
      rw [body_with_pc] at hBody
      let next := advanceColumn (bodyResult s)
      have hBump : execute materializeProgram 1 (bodyResult s) = some next := by
        simp [execute,step,materializeProgram,embedProgram,entryCode,suffix,quotientProgram,
          relocateInstruction,body_pc,next,advanceColumn]
      have hFix : fixedIndices s next := by
        simpa [next,advanceColumn,fixedIndices] using body_fixed s
      have hNext0 : next.indices 0 = side := hFix.1.trans hSide
      have hNext4 : next.indices 4 = s.indices 4 := by
        simpa [next,advanceColumn] using body_indices s 4 (by decide)
      have hNext5 : next.indices 5 = s.indices 5+1 := by
        simp [next,advanceColumn,body_one,body_indices s 5 (by decide)]
      have hNext1 : next.indices 1 = 1 := by simp [next,advanceColumn,body_one]
      have hNext7 : next.indices 7 = 2 := by
        simpa [next,advanceColumn] using (body_indices s 7 (by decide)).trans hTwo
      have hmNext : ∀ a, ¬outputWord s a → next.memory a = s.memory a :=
        body_memory_frame s hTwo hRow' hLess
      have hSepNext := separated_transfer s next hFix hSep
      have hApartNext := nodesApart_transfer s next hFix (fun a ha => hmNext a (hSep a ha)) hApart
      obtain ⟨tt,het,htt,hp,h5,h4,h1,h7,hFixed,hSepTail,hApartTail,hm,hi,hr⟩ :=
        ih next rfl hNext0 hNext1 hNext7 (by omega) (by omega) hSepNext hApartNext
      refine ⟨1+(35+(1+tt)),?_,by omega,hp,h5,h4.trans hNext4,h1,h7,
        fixedIndices_trans s next _ hFix hFixed,hSepTail,hApartTail,?_,?_,?_⟩
      · change execute materializeProgram (1+(35+(1+tt))) s = some (columnFold remaining next)
        rw [execute_add,hGuard,Option.bind_some,execute_add,hBody,Option.bind_some,
          execute_add,hBump,Option.bind_some]
        exact het
      · intro a ha
        exact (hm a (fun hb => ha ((outputWord_transfer s next hFix a).mp hb))).trans (hmNext a ha)
      · intro i hi'
        refine (hi i hi').trans ?_
        simpa [next,advanceColumn,show i ≠ 5 by omega] using
          body_indices s i ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      · intro i hi'
        exact (hr i hi').trans (body_registers s i hi')

theorem rowFold_execution (side remaining : ℕ) (s : MachineState)
    (hpc : s.pc = 3) (hSide : s.indices 0 = side) (hOne : s.indices 1 = 1)
    (hTwo : s.indices 7 = 2) (hRemaining : s.indices 4+remaining = side)
    (hSep : separated s) (hApart : nodesApart s) :
    ∃ ticks, execute materializeProgram ticks s = some (rowFold side remaining s) ∧
      ticks ≤ remaining*(37*side+4)+1 ∧ (rowFold side remaining s).pc = 43 ∧
      (rowFold side remaining s).indices 4 = side ∧
      (rowFold side remaining s).indices 1 = 1 ∧ (rowFold side remaining s).indices 7 = 2 ∧
      fixedIndices s (rowFold side remaining s) ∧ separated (rowFold side remaining s) ∧
      nodesApart (rowFold side remaining s) ∧
      (∀ a, ¬outputWord s a → (rowFold side remaining s).memory a = s.memory a) ∧
      (∀ i, 24 ≤ i → (rowFold side remaining s).indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → (rowFold side remaining s).registers i = s.registers i) := by
  induction remaining generalizing s with
  | zero =>
      have hNot : ¬s.indices 4 < s.indices 0 := by omega
      refine ⟨1,?_,by simp,rfl,by simpa only [rowFold,Nat.add_zero] using hRemaining,
        hOne,hTwo,?_,hSep,hApart,?_,?_,?_⟩
      · simp [execute,step,materializeProgram,embedProgram,entryCode,suffix,quotientProgram,hpc,hNot,rowFold]
      · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      · intro a ha;rfl
      · intro i hi;rfl
      · intro i hi;rfl
  | succ remaining ih =>
      have hLess : s.indices 4 < side := by omega
      have hPrefix : execute materializeProgram 2 s = some (resetColumn s) := by
        simp [execute,step,materializeProgram,embedProgram,entryCode,suffix,quotientProgram,
          hpc,show s.indices 4 < s.indices 0 by omega,resetColumn]
      obtain ⟨tc,hec,htc,hpcC,h5C,h4C,h1C,h7C,hFixC,hSepC,hApartC,hmC,hiC,hrC⟩ :=
        columnFold_execution side side (resetColumn s) rfl hSide hOne hTwo hLess
          (by simp [resetColumn]) hSep hApart
      let next := advanceRow (columnFold side (resetColumn s))
      have hBump : execute materializeProgram 1 (columnFold side (resetColumn s)) = some next := by
        simp [execute,step,materializeProgram,embedProgram,entryCode,suffix,quotientProgram,hpcC,next,advanceRow]
      have hFix : fixedIndices s next := by
        simpa [next,advanceRow,resetColumn,fixedIndices] using hFixC
      have hNext0 : next.indices 0 = side := hFix.1.trans hSide
      have hNext4 : next.indices 4 = s.indices 4+1 := by
        change (columnFold side (resetColumn s)).indices 4+(columnFold side (resetColumn s)).indices 1 = _
        rw [h4C,h1C];rfl
      have hNext1 : next.indices 1 = 1 := h1C
      have hNext7 : next.indices 7 = 2 := h7C
      have hmNext : ∀ a, ¬outputWord s a → next.memory a = s.memory a := hmC
      have hSepNext : separated next := hSepC
      have hApartNext : nodesApart next := hApartC
      obtain ⟨tt,het,htt,hp,h4,h1,h7,hFixed,hSepTail,hApartTail,hm,hi,hr⟩ :=
        ih next rfl hNext0 hNext1 hNext7 (by omega) hSepNext hApartNext
      refine ⟨2+(tc+(1+tt)),?_,by nlinarith only [htc,htt],hp,h4,h1,h7,
        fixedIndices_trans s next _ hFix hFixed,hSepTail,hApartTail,?_,?_,?_⟩
      · change execute materializeProgram (2+(tc+(1+tt))) s = some (rowFold side remaining next)
        rw [execute_add,hPrefix,Option.bind_some,execute_add,hec,Option.bind_some,
          execute_add,hBump,Option.bind_some]
        exact het
      · intro a ha
        exact (hm a (fun hb => ha ((outputWord_transfer s next hFix a).mp hb))).trans (hmNext a ha)
      · intro i hi'
        exact (hi i hi').trans (by simpa [next,advanceRow,resetColumn,show i ≠ 4 by omega,show i ≠ 5 by omega] using hiC i hi')
      · intro i hi'
        exact (hr i hi').trans (hrC i hi')

end NLANodewiseMaterializeExecution
