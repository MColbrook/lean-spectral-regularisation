module

public import SpectralRegularisation.Implementation.QuotientFFTControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTAdvance
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientFFTProgram NLAQuotientFFTCalls NLAQuotientFFTCached
open NLAQuotientFFTInvariant NLAQuotientFFTGeometry NLAQuotientFFTControl

theorem advance_invariant (half power : Program)
    (ell D step source arena stage current dest other : ℕ) (initial before after : MachineState)
    (hs : stage < ell) (hD0 : 0 < D) (hD : step*(2^(ell-1))=D)
    (h : RunInvariant ell D step source arena initial stage current dest other before)
    (hnext : before.indices 63114=(2^(ell-stage))/2)
    (hr : NLAQuotientFFTStageRoot.Result D (2^stage) ((2^(ell-stage))/2) step current dest before after) :
    RunInvariant ell D step source arena initial (stage+1) dest other dest
      (countedLoopBump (prepared half power 8 9 advanceAssignments after)
        63105 63191 (address half power 3)) := by
  have hc : Cached ell D step source arena (2^ell) stage (2^stage) (2^(ell-stage)) current dest other after :=
    cached_of_high _ _ _ _ _ _ _ _ _ _ _ _ before after h.cached
      (fun i hi=>hr.indexFrame i (by omega))
  have hn : after.indices 63114=(2^(ell-stage))/2 :=
    (hr.indexFrame 63114 (by decide)).trans hnext
  have hAdvance:=advance_cached half power ell D step source arena (2^ell) stage (2^stage)
    (2^(ell-stage)) current dest other ((2^(ell-stage))/2) after hc hn
  have hWidth : 2*(2^stage)=2^(stage+1):=by rw [pow_succ];omega
  have hGroup : (2^(ell-stage))/2=2^(ell-(stage+1)):=next_groups ell stage hs
  rw [hWidth,hGroup] at hAdvance
  have hIndices :
      (countedLoopBump (prepared half power 8 9 advanceAssignments after) 63105 63191 (address half power 3)).indices=
      (countedLoopBump (run advanceAssignments after) 63105 63191 (address half power 3)).indices := by
    dsimp only [countedLoopBump]
    rw [prepared_indices]
  have hCached : Cached ell D step source arena (2^ell) (stage+1) (2^(stage+1))
      (2^(ell-(stage+1))) dest other dest
      (countedLoopBump (prepared half power 8 9 advanceAssignments after) 63105 63191 (address half power 3)) :=
    cached_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ hAdvance (fun i _=>congrFun hIndices i)
  have hInput : NLAQuotientFFTStockham.Invariant stage (2*((2^(ell-stage))/2))
      ((NLAQuotientFFTPrincipalRoot.quotientRoot ℂ D)^step)
      (coefficientClasses D source initial.memory) (coefficientClasses D current before.memory) := by
    rw [←next_groups_double ell stage hs]
    exact h.values
  have hValues:=NLAQuotientFFTStageRoot.encoded_stage D step stage ((2^(ell-stage))/2)
    current dest before after (capacity_for_stage ell stage D step hs hD) hD0 hr
      (coefficientClasses D source initial.memory) hInput
  have hVolume : NLAQuotientFFTStageGeometry.bufferWords D (2^stage) ((2^(ell-stage))/2)=bufferSpan ell D := by
    unfold NLAQuotientFFTStageGeometry.bufferWords bufferSpan
    rw [stage_volume ell stage D hs]
    ring
  have hBounds:=buffer_pair_bounds ell D arena dest other h.buffers
  refine ⟨hCached,by omega,buffer_pair_swap ell D arena dest other h.buffers,
    Or.inr ⟨by omega,rfl⟩,?_,?_,?_,?_⟩
  · change NLAQuotientFFTStockham.Invariant (stage+1) (2^(ell-(stage+1)))
      ((NLAQuotientFFTPrincipalRoot.quotientRoot ℂ D)^step)
      (coefficientClasses D source initial.memory)
      (coefficientClasses D dest (prepared half power 8 9 advanceAssignments after).memory)
    rw [prepared_memory,←hGroup]
    exact hValues
  · intro x hx
    change (prepared half power 8 9 advanceAssignments after).memory x=initial.memory x
    rw [prepared_memory]
    have hd : x < dest ∨ dest+NLAQuotientFFTStageGeometry.bufferWords D (2^stage) ((2^(ell-stage))/2) ≤ x := by
      rw [hVolume]
      rcases hx with hx|hx
      · left;omega
      · right;omega
    exact (hr.memoryFrame x hd).trans (h.memoryFrame x hx)
  · intro i hi
    change Function.update (prepared half power 8 9 advanceAssignments after).indices 63105
      ((prepared half power 8 9 advanceAssignments after).indices 63105+
        (prepared half power 8 9 advanceAssignments after).indices 63191) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠63105),prepared_indices]
    calc
      _=after.indices i:=assignments_high advanceAssignments
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) after i hi
      _=before.indices i:=hr.indexFrame i (by omega)
      _=initial.indices i:=h.indexFrame i hi
  · intro i hi
    exact (congrFun (prepared_reals half power 8 9 advanceAssignments after) i).trans
      ((hr.realFrame i hi).trans (h.realFrame i hi))

end NLAQuotientFFTAdvance
