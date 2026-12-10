module

/- Reserved raw metadata and center words through the actual copy/query chain. -/
public import SpectralRegularisation.Implementation.ReadOnlyRadiiSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReadOnlyRadiiFrames
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAReadOnlyRadiiProgram NLAReadOnlyRadiiSetup NLAPolynomialDegree

structure Caches (N source arena B : ℕ) (c : ℂ) (s : MachineState) : Prop where
  count : s.indices 4200=N
  sourceBase : s.indices 4201=source
  arenaBase : s.indices 4202=arena
  querySource : s.indices 4203=arena
  queryArena : s.indices 4204=arena+2*N
  precision : s.indices 4205=B
  zero : s.indices 4206=0
  centerReal : s.registers 250=c.re
  centerImag : s.registers 251=c.im

theorem Caches.transfer (N source arena B : ℕ) (c : ℂ) {s t : MachineState}
    (h : Caches N source arena B c s)
    (hi : ∀ r, 4200 ≤ r → r ≤ 4206 → t.indices r=s.indices r)
    (hr : ∀ r, 250 ≤ r → r ≤ 251 → t.registers r=s.registers r) : Caches N source arena B c t := by
  exact ⟨(hi 4200 (by decide) (by decide)).trans h.count,
    (hi 4201 (by decide) (by decide)).trans h.sourceBase,
    (hi 4202 (by decide) (by decide)).trans h.arenaBase,
    (hi 4203 (by decide) (by decide)).trans h.querySource,
    (hi 4204 (by decide) (by decide)).trans h.queryArena,
    (hi 4205 (by decide) (by decide)).trans h.precision,
    (hi 4206 (by decide) (by decide)).trans h.zero,
    (hr 250 (by decide) (by decide)).trans h.centerReal,
    (hr 251 (by decide) (by decide)).trans h.centerImag⟩

theorem cache_correct (N source arena B : ℕ) (c : ℂ) (s : MachineState)
    (hN : s.indices 0=N) (hSource : s.indices 15=source) (hArena : s.indices 17=arena)
    (hB : s.indices 197=B) (hCenter : (⟨s.registers 0,s.registers 1⟩:ℂ)=c) :
    Caches N source arena B c (cacheResult s) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,_,_,_,_,_,_⟩ := cache_values N source arena B s hN hSource hArena hB
  obtain ⟨hReal,hImag⟩ := cache_center s
  exact ⟨h0,h1,h2,h3,h4,h5,h6,hReal.trans (congrArg Complex.re hCenter),
    hImag.trans (congrArg Complex.im hCenter)⟩

theorem cache_center_result (N source arena B : ℕ) (c : ℂ) (assignments : List Assignment)
    (s : MachineState) (h : Caches N source arena B c s)
    (hDest : ∀ a ∈ assignments, destination a < 4200) :
    Caches N source arena B c (centerResult assignments s) := by
  apply Caches.transfer N source arena B c h
  · intro r hr hu
    apply center_index_outside
    intro a ha
    have h := hDest a ha
    omega
  · intro r hr hu
    exact (center_registers assignments s).2.2 r (by omega)

theorem cache_query (N source arena B : ℕ) (c : ℂ) (s : MachineState)
    (h : Caches N source arena B c s) : Caches N source arena B c (centerResult queryAssignments s) := by
  apply cache_center_result N source arena B c queryAssignments s h
  simp [queryAssignments,destination]

theorem cache_restore (N source arena B : ℕ) (c : ℂ) (s : MachineState)
    (h : Caches N source arena B c s) : Caches N source arena B c (centerResult restoreAssignments s) := by
  apply cache_center_result N source arena B c restoreAssignments s h
  simp [restoreAssignments,destination]

theorem query_arguments (N source arena B : ℕ) (c : ℂ) (s : MachineState)
    (h : Caches N source arena B c s) :
    (centerResult queryAssignments s).indices 0=N ∧
    (centerResult queryAssignments s).indices 15=arena ∧
    (centerResult queryAssignments s).indices 17=arena+2*N ∧
    (centerResult queryAssignments s).indices 197=B ∧
    (⟨(centerResult queryAssignments s).registers 0,(centerResult queryAssignments s).registers 1⟩:ℂ)=c := by
  obtain ⟨h0,h15,h17,h197⟩ := query_values s h.zero
  refine ⟨h0.trans h.count,h15.trans h.querySource,h17.trans h.queryArena,h197.trans h.precision,?_⟩
  apply Complex.ext
  · exact (center_registers queryAssignments s).1.trans h.centerReal
  · exact (center_registers queryAssignments s).2.1.trans h.centerImag

theorem restore_arguments (N source arena B : ℕ) (c : ℂ) (s : MachineState)
    (h : Caches N source arena B c s) :
    (centerResult restoreAssignments s).indices 0=N ∧
    (centerResult restoreAssignments s).indices 15=source ∧
    (centerResult restoreAssignments s).indices 17=arena ∧
    (centerResult restoreAssignments s).indices 197=B ∧
    (⟨(centerResult restoreAssignments s).registers 0,(centerResult restoreAssignments s).registers 1⟩:ℂ)=c := by
  obtain ⟨h0,h15,h17,h197⟩ := restore_values s h.zero
  refine ⟨h0.trans h.count,h15.trans h.sourceBase,h17.trans h.arenaBase,h197.trans h.precision,?_⟩
  apply Complex.ext
  · exact (center_registers restoreAssignments s).1.trans h.centerReal
  · exact (center_registers restoreAssignments s).2.1.trans h.centerImag

theorem query_arena_le_workspace (radix m B arena : ℕ) :
    arena+2*(m+1) ≤ workspaceEnd radix m B arena := by
  unfold workspaceEnd NLATranslatedRadiiSetup.workspaceEnd
  apply le_trans ?_ (le_max_left _ _)
  unfold NLATaylorTranslationSetup.workspaceEnd
  omega

theorem copied_coefficients (N source arena : ℕ) (p : Polynomial ℂ) (initial final : MachineState)
    (h : NLAPolynomialPadCopy.PadCopyOutput N N source arena p initial final) :
    ∀ i < N, readComplex final.memory arena i=p.coeff i := by
  intro i hi
  exact (h.coefficients i hi).trans (NLANewtonReciprocal.truncate_coeff_below N p i hi)

theorem low_source_words {N source arena : ℕ} (initial final : MachineState)
    (hSeparate : source+2*N ≤ arena) (hMem : ∀ x, x < arena → final.memory x=initial.memory x) :
    ∀ i < N, readComplex final.memory source i=readComplex initial.memory source i := by
  intro i hi
  exact NLAPolynomialPadCopy.readComplex_congr source i (hMem _ (by omega)) (hMem _ (by omega))

end NLAReadOnlyRadiiFrames
end
