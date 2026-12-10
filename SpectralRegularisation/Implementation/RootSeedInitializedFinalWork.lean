module

public import SpectralRegularisation.Implementation.RootSeedInitializedOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation NLARootSeedStages

theorem final_fields (s r : MachineState) :
    (finalState s r).memory=r.memory ∧ (finalState s r).registers=r.registers ∧
    (finalState s r).indices 0=s.indices 0 ∧
    (finalState s r).indices 15=s.indices 15 ∧
    (finalState s r).indices 16=s.indices 16 ∧
    (finalState s r).indices 17=s.indices 17 ∧
    (finalState s r).indices 18=s.indices 18 ∧
    (finalState s r).indices 19=s.indices 19 ∧
    (finalState s r).indices 20=s.indices 20 ∧
    (finalState s r).indices 21=s.indices 21 ∧
    (finalState s r).indices 22=s.indices 22 :=by
  have h:=shiftedFinal_fields sources {restoredState s {r with pc:=0} with pc:=0}
  refine ⟨h.1,h.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (congrFun h.2.2 0).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 15).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 16).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 17).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 18).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 19).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 20).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 21).trans (by simp [restoredState,Function.update_apply])
  · exact (congrFun h.2.2 22).trans (by simp [restoredState,Function.update_apply])

theorem final_high (s r : MachineState) (i : ℕ) (hi : 61100 ≤ i) :
    (finalState s r).indices i=r.indices i :=by
  have h:=shiftedFinal_fields sources {restoredState s {r with pc:=0} with pc:=0}
  exact (congrFun h.2.2 i).trans (by
    simp [restoredState,Function.update_apply,show i ≠ 0 by omega,
      show i ≠ 15 by omega,show i ≠ 16 by omega,show i ≠ 17 by omega,
      show i ≠ 18 by omega,show i ≠ 19 by omega,show i ≠ 20 by omega,
      show i ≠ 21 by omega,show i ≠ 22 by omega])

theorem prepared_eta {s a : MachineState} (hA : ArrayData s a) :
    (preparedState s a).registers 88=s.registers 89/128 :=
  (prepared_fields s a).2.2.1.trans (congrArg (fun x : ℝ => x/128) (hA.reals 89 (by decide)))

theorem reduction_output_cache {s a r : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hA : ArrayData s a)
    (hR : NLARootSeedReductionMachine.Output (reductionEntryState s a) r pairs) :
    Cache s r :=by
  apply (entry_cache hA).preserved
  intro i hi
  exact hR.indices i (by unfold cacheIndex at hi;omega)

theorem chain_outside {s a r : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hA : ArrayData s a)
    (hR : NLARootSeedReductionMachine.Output (reductionEntryState s a) r pairs) :
    ∀addr,
      (addr < s.indices 16 ∨ s.indices 16+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 17 ∨ s.indices 17+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 18 ∨ s.indices 18+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 19 ∨ s.indices 19+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 20 ∨ s.indices 20+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 21 ∨ s.indices 21+2*s.indices 0 ≤ addr) →
      (addr < s.indices 22 ∨ s.indices 22+2*s.indices 0 ≤ addr) →
      (finalState s r).memory addr=s.memory addr :=by
  intro addr hH hU hV hK hW hX hY
  exact (congrFun (final_fields s r).1 addr).trans
    ((hR.outside addr hH hU hV hK hW hX hY).trans (hA.outside addr hH hU hV))

theorem chain_input {s a r : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : Layout s) (hA : ArrayData s a)
    (hR : NLARootSeedReductionMachine.Output (reductionEntryState s a) r pairs) :
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15)
      (finalState s r).memory=inputMatrix s :=by
  have hHU:=hL.hu
  have hUV:=hL.uv
  have hVK:=hL.vk
  have hKW:=hL.kw
  have hWX:=hL.wx
  have hXY:=hL.xy
  have hAH:=hL.ah
  have hLeft : ∀addr, addr < s.indices 16 → (finalState s r).memory addr=s.memory addr :=by
    intro addr ha
    exact chain_outside hA hR addr (Or.inl ha)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  ext row col
  have hj : row.val*s.indices 0+col.val < s.indices 0*s.indices 0 :=by
    simpa only [Nat.mul_comm] using
      NLARootSeedKrylovMachine.flat_index_lt (s.indices 0) row.val col.val row.isLt col.isLt
  have h0 : s.indices 15+2*(row.val*s.indices 0+col.val) < s.indices 16 :=by omega
  have h1 : s.indices 15+2*(row.val*s.indices 0+col.val)+1 < s.indices 16 :=by omega
  simp only [inputMatrix,NLARootSeedKrylovWordBridge.matrixWords,
    NLAMonicDivisionMachine.readComplex,hLeft _ h0,hLeft _ h1]

theorem initialized_clock_bound (n b tp tr : ℕ) (hb : b ≤ 8+4*n)
    (hp : tp ≤ 30*n*n+4*n+3*b+119)
    (hr : tr ≤ NLARootSeedReductionMachine.reductionClock n b) :
    tp+1+tr+1+9+1 ≤ 700*(n+1)^3 :=by
  have hmul : 7*n*n*b ≤ 7*n*n*(8+4*n):=Nat.mul_le_mul_left (7*n*n) hb
  unfold NLARootSeedReductionMachine.reductionClock at hr
  calc
    _ ≤ (30*n*n+4*n+3*(8+4*n)+119)+1+
        (500*(n+1)^3+7*n*n*(8+4*n))+1+9+1 :=by
      have hb3:=Nat.mul_le_mul_left 3 hb
      omega
    _ ≤ 700*(n+1)^3 :=by ring_nf;omega

end NLARootSeedInitializedMachine
end
