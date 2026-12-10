module

public import SpectralRegularisation.Implementation.QuotientFFTStageInnerLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageOuterLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientFFTStageProgram NLAQuotientFFTStageCalls NLAQuotientFFTStageCached
open NLAQuotientFFTStageGeometry NLAQuotientFFTStageInvariant NLAQuotientFFTStageExecution
open NLAQuotientFFTStageInnerLoop

def stageClock (D M g : ℕ) : ℕ := g*(M*(32*D+25)+7)+17

theorem completed_group (leaf : Program) (D M g step source output t : ℕ)
    (initial s : MachineState) (h : Invariant D M g step source output initial t M s) :
    Invariant D M g step source output initial (t+1) 0
      (countedLoopBump (prepared leaf 7 8 resetAssignments s) 55206 55291 (address leaf 1)) := by
  have hc : Cached D M g step source output t 0 (prepared leaf 7 8 resetAssignments s) := by
    apply cached_transfer D M g step source output t 0 (run resetAssignments s) _
      (reset_cached D M g step source output t M s h.cached)
    intro i hi
    exact congrFun (prepared_indices leaf 7 8 resetAssignments s) i
  refine ⟨bump_outer_cached leaf D M g step source output t 0 _ hc,?_,?_,?_,?_,?_⟩
  · intro a ha b hb hd i hi
    change readComplex (prepared leaf 7 8 resetAssignments s).memory output ((a*(2*M)+b)*D+i)=_
    rw [prepared_memory]
    exact h.plus a ha b hb (by unfold Before at hd ⊢;omega) i hi
  · intro a ha b hb hd i hi
    change readComplex (prepared leaf 7 8 resetAssignments s).memory output ((a*(2*M)+b+M)*D+i)=_
    rw [prepared_memory]
    exact h.minus a ha b hb (by unfold Before at hd ⊢;omega) i hi
  · intro x hx
    change (prepared leaf 7 8 resetAssignments s).memory x=initial.memory x
    exact (congrFun (prepared_memory leaf 7 8 resetAssignments s) x).trans (h.memoryFrame x hx)
  · intro i hi
    change Function.update (prepared leaf 7 8 resetAssignments s).indices 55206
      ((prepared leaf 7 8 resetAssignments s).indices 55206+
        (prepared leaf 7 8 resetAssignments s).indices 55291) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠55206),prepared_indices]
    exact (assignments_high resetAssignments (Or.inr (Or.inl rfl)) s i hi).trans (h.indexFrame i hi)
  · intro i hi
    exact (congrFun (prepared_reals leaf 7 8 resetAssignments s) i).trans (h.realFrame i hi)

theorem outer_body (leaf : Program) (hLeaf : KernelCorrect leaf)
    (D M g step source output t : ℕ) (initial s : MachineState)
    (hp : s.pc=address leaf 2) (hcap : step*(g*M) ≤ D)
    (hsep : source+bufferWords D M g ≤ output ∨ output+bufferWords D M g ≤ source)
    (ht : t < g) (h : Invariant D M g step source output initial t 0 s) :
    ∃ticks,∃final,execute (stageProgram leaf) ticks s=some final ∧
      ticks ≤ M*(32*D+25)+5 ∧ final.pc=address leaf 8 ∧
      final.indices 55206=t ∧ final.indices 55202=g ∧ final.indices 55291=1 ∧
      Invariant D M g step source output initial (t+1) 0
        (countedLoopBump final 55206 55291 (address leaf 1)) := by
  let ready:=prepared leaf 2 3 resetAssignments s
  have hReady : Invariant D M g step source output initial t 0 ready :=
    prepared_invariant leaf 2 3 D M g step source output t 0 resetAssignments
      (Or.inr (Or.inl rfl)) initial s h (reset_cached D M g step source output t 0 s h.cached)
  have eReady : execute (stageProgram leaf) 2 s=some ready :=
    setup_execution leaf 2 3 resetAssignments (by decide) rfl s hp
  obtain ⟨ticks,u,he,hpc,hu,hclock⟩:=inner_loop leaf hLeaf D M g step source output t
    initial ready rfl hcap hsep ht hReady
  let final:=prepared leaf 7 8 resetAssignments u
  have eFinal : execute (stageProgram leaf) 2 u=some final :=
    setup_execution leaf 7 8 resetAssignments (by decide) rfl u hpc
  have hc : Cached D M g step source output t 0 final := by
    apply cached_transfer D M g step source output t 0 (run resetAssignments u) _
      (reset_cached D M g step source output t M u hu.cached)
    intro i hi
    exact congrFun (prepared_indices leaf 7 8 resetAssignments u) i
  refine ⟨2+ticks+2,final,?_,by omega,rfl,hc.outer_eq,hc.groups_eq,hc.one_eq,
    completed_group leaf D M g step source output t initial u hu⟩
  rw [execute_add,execute_add,eReady,Option.bind_some,he,Option.bind_some,eFinal]

theorem outer_loop (leaf : Program) (hLeaf : KernelCorrect leaf)
    (D M g step source output : ℕ) (initial s : MachineState)
    (hp : s.pc=address leaf 1) (hcap : step*(g*M) ≤ D)
    (hsep : source+bufferWords D M g ≤ output ∨ output+bufferWords D M g ≤ source)
    (h : Invariant D M g step source output initial 0 0 s) :
    ∃ticks,∃final,execute (stageProgram leaf) ticks s=some final ∧ final.pc=address leaf 9 ∧
      Invariant D M g step source output initial g 0 final ∧
      ticks ≤ g*(M*(32*D+25)+7)+1 := by
  let Inv:=fun t=>Invariant D M g step source output initial t 0
  have hBody : ∀(t : ℕ)(u : MachineState),t < g → u.pc=address leaf 1 →
      u.indices 55206=t → u.indices 55202=g → u.indices 55291=1 → Inv t u →
      ∃ticks,∃v,execute (stageProgram leaf) ticks {u with pc:=address leaf 2}=some v ∧
        ticks ≤ M*(32*D+25)+5 ∧ v.pc=address leaf 8 ∧ v.indices 55206=t ∧
        v.indices 55202=g ∧ v.indices 55291=1 ∧
        Inv (t+1) (countedLoopBump v 55206 55291 (address leaf 1)) := by
    intro t u ht _ _ _ _ hu
    exact outer_body leaf hLeaf D M g step source output t initial {u with pc:=address leaf 2}
      rfl hcap hsep ht (pc_invariant D M g step source output t 0 (address leaf 2) initial u hu)
  obtain ⟨ticks,f,he,hpc,_counter,_limit,_one,hfin,hclock⟩:=
    countedLoop_execution (stageProgram leaf) 55206 55202 55291
      (address leaf 1) (address leaf 2) (address leaf 8) (address leaf 9) g (M*(32*D+25)+5)
      (by decide) (by decide) (guard_outer leaf) (bump_outer leaf) Inv hBody g 0 s
      (by omega) hp h.cached.outer_eq h.cached.groups_eq h.cached.one_eq h
  have hFinal : Invariant D M g step source output initial g 0 f :=
    ⟨cached_transfer D M g step source output g 0 {f with pc:=address leaf 1} f
      hfin.cached (fun _ _=>rfl),hfin.plus,hfin.minus,hfin.memoryFrame,hfin.indexFrame,hfin.realFrame⟩
  exact ⟨ticks,f,he,hpc,hFinal,by simpa only [Nat.add_assoc] using hclock⟩

theorem stageProgram_correct (leaf : Program) (hLeaf : KernelCorrect leaf)
    (D M g step source output : ℕ) (s : MachineState) (hp : s.pc=0)
    (hD : s.indices 55100=D) (hM : s.indices 55101=M) (hg : s.indices 55102=g)
    (hs : s.indices 55103=step) (hsrc : s.indices 55104=source) (hout : s.indices 55105=output)
    (hcap : step*(g*M) ≤ D)
    (hsep : source+bufferWords D M g ≤ output ∨ output+bufferWords D M g ≤ source) :
    ∃ticks,∃final,execute (stageProgram leaf) ticks s=some final ∧ Halted (stageProgram leaf) final ∧
      ticks ≤ stageClock D M g ∧ final.pc=address leaf 9 ∧
      Invariant D M g step source output s g 0 final := by
  let ready:=prepared leaf 0 1 setupAssignments s
  have eReady : execute (stageProgram leaf) 16 s=some ready :=
    setup_execution leaf 0 1 setupAssignments (by decide) rfl s (by simpa [address] using hp)
  have hReady : Invariant D M g step source output s 0 0 ready :=
    setup_invariant leaf D M g step source output s hD hM hg hs hsrc hout
  obtain ⟨ticks,f,he,hpc,hfin,hclock⟩:=outer_loop leaf hLeaf D M g step source output s ready
    rfl hcap hsep hReady
  refine ⟨16+ticks,f,?_,program_halted leaf f hpc,?_,hpc,hfin⟩
  · rw [execute_add,eReady,Option.bind_some,he]
  · unfold stageClock
    omega

theorem stageClock_le_volume (D M g : ℕ) (hD : 0 < D) (hM : 0 < M) (hg : 0 < g) :
    stageClock D M g ≤ 100*(g*M*D) := by
  have h1 : g*M ≤ g*M*D:=by simpa using Nat.mul_le_mul_left (g*M) hD
  have hgm : g ≤ g*M:=by simpa using Nat.mul_le_mul_left g hM
  have h2 : g ≤ g*M*D:=hgm.trans h1
  have h3 : 1 ≤ g*M*D:=by omega
  unfold stageClock
  nlinarith only [h1,h2,h3]

end NLAQuotientFFTStageOuterLoop
