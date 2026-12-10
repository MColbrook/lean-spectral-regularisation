module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantSearchDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantInvariantDraftWork

@[expose] public section

/-! Complete finite pivot search. Every branch/load/test/advance is an execution of the
literal program. The memory/cache below is a local induction invariant, not an additional
ordinary-input determinant premise. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem cached_loadedPivot (k source arena : ℕ) (s : MachineState) (h : Cached k source arena s) :
    Cached k source arena (loadedPivot s) := by
  constructor
  · simpa [loadedPivot] using h.zero
  · simpa [loadedPivot] using h.one
  · simpa [loadedPivot] using h.two
  · simpa [loadedPivot] using h.order
  · simpa [loadedPivot] using h.source
  · simpa [loadedPivot] using h.arena
  · simpa [loadedPivot] using h.entries
  · simpa [loadedPivot] using h.words
  · simpa [loadedPivot] using h.realZero

theorem cached_advancedSearch (k source arena : ℕ) (s : MachineState) (h : Cached k source arena s) :
    Cached k source arena (advancedSearch s) := by
  constructor
  · simpa [advancedSearch] using h.zero
  · simpa [advancedSearch] using h.one
  · simpa [advancedSearch] using h.two
  · simpa [advancedSearch] using h.order
  · simpa [advancedSearch] using h.source
  · simpa [advancedSearch] using h.arena
  · simpa [advancedSearch] using h.entries
  · simpa [advancedSearch] using h.words
  · simpa [advancedSearch] using h.realZero

structure SearchData (k source arena j p : ℕ) (memory : ℕ→ℝ) (ar ai : ℝ) (s : MachineState) : Prop where
  cached : Cached k source arena s
  pivot : s.indices 42620=j
  row : s.indices 42621=p
  words : s.memory=memory
  exhausted : ∀ i,j ≤ i → i < p → readComplex memory arena (i*k+j)=0
  accumulatorReal : s.registers 2=ar
  accumulatorImag : s.registers 3=ai

theorem SearchData.pc_transfer {k source arena j p : ℕ} {memory : ℕ→ℝ} {ar ai : ℝ}
    {s : MachineState} (h : SearchData k source arena j p memory ar ai s) (pc : ℕ) :
    SearchData k source arena j p memory ar ai {s with pc:=pc} := by
  rcases h with ⟨hc,hj,hp,hm,he,hr,hi⟩
  rcases hc with ⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩
  exact ⟨⟨h0,h1,h2,hk,hs,ha,hn,hw,hz⟩,hj,hp,hm,he,hr,hi⟩

theorem SearchData.loaded {k source arena j p : ℕ} {memory : ℕ→ℝ} {ar ai : ℝ}
    {s : MachineState} (h : SearchData k source arena j p memory ar ai s) :
    SearchData k source arena j p memory ar ai (loadedPivot s) := by
  refine ⟨cached_loadedPivot k source arena s h.cached,?_,?_,h.words,h.exhausted,?_,?_⟩
  · simpa [loadedPivot] using h.pivot
  · simpa [loadedPivot] using h.row
  · simpa [loadedPivot] using h.accumulatorReal
  · simpa [loadedPivot] using h.accumulatorImag

theorem SearchData.tested {k source arena j p : ℕ} {memory : ℕ→ℝ} {ar ai : ℝ}
    {s : MachineState} (h : SearchData k source arena j p memory ar ai s) :
    SearchData k source arena j p memory ar ai (afterZeroTests s) := by
  exact h.pc_transfer _

theorem SearchData.advanced {k source arena j p : ℕ} {memory : ℕ→ℝ} {ar ai : ℝ}
    {s : MachineState} (h : SearchData k source arena j p memory ar ai s)
    (hz : readComplex memory arena (p*k+j)=0) :
    SearchData k source arena j (p+1) memory ar ai (advancedSearch s) := by
  refine ⟨cached_advancedSearch k source arena s h.cached,?_,?_,h.words,?_,h.accumulatorReal,h.accumulatorImag⟩
  · simpa [advancedSearch] using h.pivot
  · simp [advancedSearch,h.row,h.cached.one]
  · intro i hji hi
    by_cases hOld : i < p
    · exact h.exhausted i hji hOld
    · have heq : i=p := by omega
      simpa only [heq] using hz

theorem search_loop (k source arena j : ℕ) (memory : ℕ→ℝ) (ar ai : ℝ)
    (start : MachineState) (hpc : start.pc=25) (hj : j ≤ k)
    (h : SearchData k source arena j j memory ar ai start) :
    ∃ ticks final p,ticks ≤ 12*(k-j)+1 ∧ execute determinantProgram ticks start=some final ∧
      j ≤ p ∧ p ≤ k ∧ SearchData k source arena j p memory ar ai final ∧
      ((final.pc=37 ∧ p < k ∧ readComplex memory arena (p*k+j) ≠ 0) ∨
        (final.pc=129 ∧ p=k)) := by
  have loop : ∀ remaining p,k=p+remaining → j ≤ p → ∀ s : MachineState,s.pc=25 →
      SearchData k source arena j p memory ar ai s →
      ∃ ticks final row,ticks ≤ 12*remaining+1 ∧ execute determinantProgram ticks s=some final ∧
        p ≤ row ∧ row ≤ k ∧ SearchData k source arena j row memory ar ai final ∧
        ((final.pc=37 ∧ row < k ∧ readComplex memory arena (row*k+j) ≠ 0) ∨
          (final.pc=129 ∧ row=k)) := by
    intro remaining
    induction remaining with
    | zero =>
      intro p hk _ s hp hs
      have hpk : p=k := by omega
      refine ⟨1,{s with pc:=129},p,by omega,?_,le_rfl,by omega,hs.pc_transfer 129,Or.inr ⟨rfl,hpk⟩⟩
      simp [execute,step,determinantProgram,hp,hs.row,hs.cached.order,hpk]
    | succ remaining ih =>
      intro p hk hjp s hp hs
      have hpk : p < k := by omega
      let entry : MachineState:={s with pc:=26}
      have hEntry : SearchData k source arena j p memory ar ai entry := hs.pc_transfer 26
      have hGuard : execute determinantProgram 1 s=some entry := by
        simp [execute,step,determinantProgram,hp,hs.row,hs.cached.order,hpk,entry]
      have hValue : (⟨(loadedPivot entry).registers 4,(loadedPivot entry).registers 5⟩:ℂ)=
          readComplex memory arena (p*k+j) := by
        simpa only [hEntry.words] using search_load_value entry k p j arena
          hEntry.cached.order hEntry.row hEntry.pivot hEntry.cached.arena hEntry.cached.one hEntry.cached.two
      by_cases hz : (⟨(loadedPivot entry).registers 4,(loadedPivot entry).registers 5⟩:ℂ)=0
      · have hzRead : readComplex memory arena (p*k+j)=0 := hValue.symm.trans hz
        let next:=advancedSearch (afterZeroTests (loadedPivot entry))
        have hNext : SearchData k source arena j (p+1) memory ar ai next :=
          hEntry.loaded.tested.advanced hzRead
        obtain ⟨ticks,final,row,ht,he,hl,hu,hf,hcase⟩:=ih (p+1) (by omega) (by omega) next rfl hNext
        have hePrefix : execute determinantProgram 12 s=some next := by
          rw [show 12=1+11 from rfl,execute_add,hGuard,Option.bind_some]
          exact (search_zero_branch entry rfl hEntry.cached.realZero hz).1
        refine ⟨12+ticks,final,row,by omega,?_,by omega,hu,hf,hcase⟩
        rw [execute_add,hePrefix,Option.bind_some]
        exact he
      · obtain ⟨ticks,he,ht,hf⟩:=search_nonzero_branch entry rfl hEntry.cached.realZero hz
        refine ⟨1+ticks,afterZeroTests (loadedPivot entry),p,by omega,?_,le_rfl,by omega,
          hEntry.loaded.tested,Or.inl ⟨hf,hpk,?_⟩⟩
        · rw [execute_add,hGuard,Option.bind_some]
          exact he
        · intro hZero
          exact hz (hValue.trans hZero)
  obtain ⟨ticks,final,p,ht,he,hl,hu,hf,hcase⟩:=loop (k-j) j (by omega) le_rfl start hpc h
  exact ⟨ticks,final,p,ht,he,hl,hu,hf,hcase⟩

theorem pivot_search (k source arena j : ℕ) (s : MachineState) (hp : s.pc=25)
    (hj : j ≤ k) (hc : Cached k source arena s)
    (hJ : s.indices 42620=j) (hP : s.indices 42621=j) :
    ∃ ticks final p,execute determinantProgram ticks s=some final ∧ ticks ≤ 12*(k-j)+1 ∧
      j ≤ p ∧ p ≤ k ∧ final.indices 42621=p ∧ Cached k source arena final ∧
      final.memory=s.memory ∧ final.registers 2=s.registers 2 ∧ final.registers 3=s.registers 3 ∧
      ((final.pc=37 ∧ p < k ∧ readComplex s.memory arena (p*k+j) ≠ 0) ∨
        (final.pc=129 ∧ ∀ i,j ≤ i → i < k → readComplex s.memory arena (i*k+j)=0)) := by
  have hData : SearchData k source arena j j s.memory (s.registers 2) (s.registers 3) s := by
    refine ⟨hc,hJ,hP,rfl,?_,rfl,rfl⟩
    intro i hji hi
    omega
  obtain ⟨ticks,final,p,ht,he,hl,hu,hf,hcase⟩:=search_loop k source arena j s.memory
    (s.registers 2) (s.registers 3) s hp hj hData
  refine ⟨ticks,final,p,he,ht,hl,hu,hf.row,hf.cached,hf.words,
    hf.accumulatorReal,hf.accumulatorImag,?_⟩
  rcases hcase with hFound|⟨hFail,hpk⟩
  · exact Or.inl hFound
  · refine Or.inr ⟨hFail,?_⟩
    simpa only [hpk] using hf.exhausted

end NLAExactPivotDeterminantDraft
