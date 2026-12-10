module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryAdoptionInputsWork
public import SpectralRegularisation.Implementation.RootGeneralInverseArgsWork

@[expose] public section

/-! Snapshot the eleven source pointers and dimensions and the two newly
computed pointers from the same adoption state in thirteen charged copies.
The earlier source program already stores zero at index 113799. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryLayout

def originalCacheCode : List Assignment := [
  .add 129000 113700 113799,
  .add 129001 113701 113799,
  .add 129002 113702 113799,
  .add 129003 113703 113799,
  .add 129004 113704 113799,
  .add 129005 113705 113799,
  .add 129006 113706 113799,
  .add 129007 113707 113799,
  .add 129008 113708 113799,
  .add 129009 113709 113799,
  .add 129010 113710 113799,
  .add 129011 91088 113799,
  .add 129012 125022 113799]

structure OriginalBank (n r v lambda Q F S query X W B basis gen : ℕ) (a : MachineState) : Prop where
  order : a.indices 129000=n
  rightRank : a.indices 129001=r
  leftRank : a.indices 129002=v
  lambda : a.indices 129003=lambda
  q : a.indices 129004=Q
  f : a.indices 129005=F
  leftFactor : a.indices 129006=S
  query : a.indices 129007=query
  x : a.indices 129008=X
  w : a.indices 129009=W
  front : a.indices 129010=B
  basis : a.indices 129011=basis
  gen : a.indices 129012=gen

theorem OriginalBank.transfer {n r v lambda Q F S query X W B basis gen : ℕ} {s f : MachineState}
    (h : OriginalBank n r v lambda Q F S query X W B basis gen s)
    (idx : ∀ i,129000 ≤ i → f.indices i=s.indices i) :
    OriginalBank n r v lambda Q F S query X W B basis gen f :=
  ⟨(idx 129000 (by decide)).trans h.order,
   (idx 129001 (by decide)).trans h.rightRank,
   (idx 129002 (by decide)).trans h.leftRank,
   (idx 129003 (by decide)).trans h.lambda,
   (idx 129004 (by decide)).trans h.q,
   (idx 129005 (by decide)).trans h.f,
   (idx 129006 (by decide)).trans h.leftFactor,
   (idx 129007 (by decide)).trans h.query,
   (idx 129008 (by decide)).trans h.x,
   (idx 129009 (by decide)).trans h.w,
   (idx 129010 (by decide)).trans h.front,
   (idx 129011 (by decide)).trans h.basis,
   (idx 129012 (by decide)).trans h.gen⟩

theorem original_cache_frame (s : MachineState) (i : ℕ) (hi : i < 129000 ∨ 129013 ≤ i) :
    (run originalCacheCode s).indices i=s.indices i := by
  apply run_index_outside
  intro k hk
  have bounds : ∀ a ∈ originalCacheCode,129000 ≤ destination a ∧ destination a < 129013 := by decide
  have := bounds k hk
  omega

theorem original_cache {n r v lambda Q F S query X W B : ℕ} (a : MachineState)
    (old : NLALocalIterationCandidateData.Cache n r v lambda Q F S query X W B a) :
    OriginalBank n r v lambda Q F S query X W B (a.indices 91088) (a.indices 125022)
      (run originalCacheCode a) := by
  let f:=run originalCacheCode a
  have hz : f.indices 113799=0 := (original_cache_frame a 113799 (Or.inl (by decide))).trans old.zero_eq
  have eqs:=NLANaturalIndexSSA.run_equations originalCacheCode (by decide) a
  have cp (d k : ℕ) (hk : k < 129000) (hm : Assignment.add d k 113799 ∈ originalCacheCode) :
      f.indices d=a.indices k := by
    have hh:=eqs _ hm
    change f.indices d=f.indices k+f.indices 113799 at hh
    rw [hz,Nat.add_zero] at hh
    exact hh.trans (original_cache_frame a _ (Or.inl hk))
  exact ⟨(cp 129000 113700 (by decide) (by decide)).trans old.n_eq,
    (cp 129001 113701 (by decide) (by decide)).trans old.r_eq,
    (cp 129002 113702 (by decide) (by decide)).trans old.s_eq,
    (cp 129003 113703 (by decide) (by decide)).trans old.lambda_eq,
    (cp 129004 113704 (by decide) (by decide)).trans old.Q_eq,
    (cp 129005 113705 (by decide) (by decide)).trans old.F_eq,
    (cp 129006 113706 (by decide) (by decide)).trans old.S_eq,
    (cp 129007 113707 (by decide) (by decide)).trans old.z_eq,
    (cp 129008 113708 (by decide) (by decide)).trans old.X_eq,
    (cp 129009 113709 (by decide) (by decide)).trans old.W_eq,
    (cp 129010 113710 (by decide) (by decide)).trans old.B_eq,
    (cp 129011 91088 (by decide) (by decide)),
    (cp 129012 125022 (by decide) (by decide))⟩

theorem original_cache_layout (a : MachineState) : memoryLayout (run originalCacheCode a)=memoryLayout a := by
  unfold memoryLayout
  simp only [original_cache_frame a _ (Or.inl (by decide : 0<129000)),
    original_cache_frame a _ (Or.inl (by decide : 1<129000)),
    original_cache_frame a _ (Or.inl (by decide : 113703<129000)),
    original_cache_frame a _ (Or.inl (by decide : 113707<129000)),
    original_cache_frame a _ (Or.inl (by decide : 113704<129000)),
    original_cache_frame a _ (Or.inl (by decide : 125022<129000)),
    original_cache_frame a _ (Or.inl (by decide : 31<129000))]

end NLARootGeneralGenerator
end
