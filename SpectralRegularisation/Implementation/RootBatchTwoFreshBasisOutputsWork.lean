module

public import SpectralRegularisation.Implementation.RootBatchNamedBasisAboveEntryWork
public import SpectralRegularisation.Implementation.RootBatchGrowingNamedFactorWorkspaceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLAFFTClientCauchyDenseCanonicalData

/-- Workspace refinement of the checked RootAssemblyGrowingBothThinFactorsWork.factor_both_sources execution. -/
theorem two_factors_with_lower_bounds (s:MachineState) (pc:s.pc=0) {n k rp lp:ℕ}
    (dim:s.indices 184000=n) (width:s.indices 184001=k) (right:s.indices 184010=rp) (left:s.indices 184103=lp)
    (rs:rp+2*(n*k)≤s.indices 31) (ls:lp+2*(n*k)≤s.indices 31):
    ∃ t f,execute twoFactors t s=some f ∧ Halted twoFactors f ∧
      f.indices 31=s.indices 31+2*NLALocalIterationLowNumeratorInitializationProgram.arenaWords n k ∧ t≤4400*(n+1)*(k+1)^2+17 ∧
      ThinFactor (rawMatrix s.memory rp n k) (f.indices 184020) (f.indices 184021) (f.indices 184022) f ∧
      ThinFactor (rawMatrix s.memory lp n k) (f.indices 132853) (f.indices 132854) (f.indices 132780) f ∧
      s.indices 31≤f.indices 31 ∧ (∀ z,z<s.indices 31 → f.memory z=s.memory z) ∧
      (∀ i:ℕ,184000 ≤ i → i∉[184099,184020,184021,184022,184010] → f.indices i=s.indices i) ∧
      s.indices 31≤f.indices 184021 ∧ s.indices 31≤f.indices 132854:=by
  obtain ⟨u,b,ex,hb,time,fac,grows,old,savedIndices⟩:=factor_named_source s pc dim width right rs
  let b0:MachineState:={b with pc:=0}
  let c:=run switchToLeft b0
  let c0:MachineState:={c with pc:=0}
  have go:=program_correct switchToLeft b0 rfl
  have ix(i:ℕ)(hi:i∉switchToLeft.map destination):c0.indices i=b.indices i:=by
    change (run switchToLeft b0).indices i=b0.indices i
    apply run_index_outside;intro x hx eq;exact hi (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
  have fs:c0.indices 31=b.indices 31:=ix 31 (by decide)
  have mem:c0.memory=b.memory:=run_memory _ _
  have ports:c0.indices 184010=b.indices 184103 ∧ c0.indices 184020=b.indices 132853 ∧
      c0.indices 184021=b.indices 132854 ∧ c0.indices 184022=b.indices 132780:=by
    simp [c0,c,b0,switchToLeft,run,applyAssignment,destination,value,Function.update]
  have cp(i:ℕ)(h:184000 ≤ i)(ni:i∉[184099,184020,184021,184022,184010]):c0.indices i=s.indices i:=by
    apply (ix i (by simpa [switchToLeft,destination] using ni)).trans
    exact savedIndices _ h (by simp at ni;exact ni.1)
  have flat:rawMatrix c0.memory lp n k=rawMatrix s.memory lp n k:=
    NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ (fun x hx=>(congrFun mem x).trans (old x hx)) (by simpa [Nat.mul_assoc] using ls)
  obtain ⟨v,f,eb,hf,vTime,lFactor,vGrow,vOld,frame⟩:=factor_named_source c0 rfl
    ((cp _ (by decide) (by decide)).trans dim) ((cp _ (by decide) (by decide)).trans width)
    (ports.1.trans ((savedIndices _ (by decide) (by decide)).trans left)) (ls.trans (grows.trans fs.ge))
  rw [flat] at lFactor
  have survivor:=fac.transport (f:=f) (fs.ge.trans vGrow) (fun x hx=>(vOld x (fs ▸ hx)).trans (congrFun mem x))
  have stored: f.indices 184020=b.indices 132853 ∧ f.indices 184021=b.indices 132854 ∧ f.indices 184022=b.indices 132780:=
    ⟨(frame _ (by decide) (by decide)).trans ports.2.1,(frame _ (by decide) (by decide)).trans ports.2.2.1,
     (frame _ (by decide) (by decide)).trans ports.2.2.2⟩
  have first:=execute_sequence _ _ _ _ _ _ _ ex hb go.1
  let finish:=relocateState (sequenceProgram namedFactor (program switchToLeft)).length f
  refine ⟨_,finish,execute_sequence _ _ _ _ _ _ _ first (halted_sequence _ _ _ go.2.1) eb,halted_sequence _ _ _ hf,?_,?_,
    ?_,lFactor,grows.trans (fs.ge.trans vGrow),?_,?_,?_,?_⟩
  · have uF:=named_factor_workspace s b pc dim width right rs ex hb
    have vF:=named_factor_workspace c0 f rfl ((cp _ (by decide) (by decide)).trans dim) ((cp _ (by decide) (by decide)).trans width)
      (ports.1.trans ((savedIndices _ (by decide) (by decide)).trans left)) (ls.trans (grows.trans fs.ge)) eb hf
    change f.indices 31=_
    rw [vF,fs,uF];omega
  · change u+1+5+1+v≤_
    rw [show 4400*(n+1)*(k+1)^2=2*(2200*(n+1)*(k+1)^2) by ring];omega
  · change ThinFactor _ (f.indices 184020) (f.indices 184021) (f.indices 184022) f
    rw [stored.1,stored.2.1,stored.2.2];exact survivor
  · intro z hz;exact ((vOld z (hz.trans_le (grows.trans fs.ge))).trans (congrFun mem z)).trans (old z hz)
  · intro i hi ni
    exact (frame _ hi (by simp at ni;exact ni.1)).trans (cp _ hi ni)
  · change s.indices 31≤f.indices 184021;rw [stored.2.1]
    exact named_basis_is_fresh s b pc dim width right rs ex hb
  · have srcL:=ports.1.trans ((savedIndices _ (by decide) (by decide)).trans left)
    exact (grows.trans fs.ge).trans (named_basis_is_fresh c0 f rfl ((cp _ (by decide) (by decide)).trans dim)
      ((cp _ (by decide) (by decide)).trans width) srcL (ls.trans (grows.trans fs.ge)) eb hf)
end NLARootBatch.FactoredPerturbation
end
