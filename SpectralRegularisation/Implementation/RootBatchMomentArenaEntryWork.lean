module

public import SpectralRegularisation.Implementation.RootBatchMomentArenaRoutingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
structure MomentOperands (a : MachineState) (n : ℕ) (u v : ℕ→ℂ) (labels positions : ℕ→ℕ) : Prop where
  count : a.indices 185351=n
  labelSpan : ∀ i,i<n → a.indices 185350+i<a.indices 31
  mapSpan : ∀ i,i<n → a.indices 185355+labels i<a.indices 31
  featureSpan : ∀ i,i<n → mappedDotFeatureAt a i+2≤a.indices 31
  productSpan : ∀ i,i<n → a.indices 185356+2*positions i+2≤a.indices 31
  labelWords : ∀ i,i<n → a.memory (a.indices 185350+i)=(labels i:ℝ)
  mapWords : ∀ i,i<n → a.memory (a.indices 185355+labels i)=(positions i:ℝ)
  featureWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory (mappedDotFeatureAt a i) 0=u i
  productWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory (a.indices 185356+2*positions i) 0=v i
theorem MomentOperands.transport {a b : MachineState} {n : ℕ} {u v : ℕ→ℂ} {labels positions : ℕ→ℕ}
    (d : MomentOperands a n u v labels positions)
    (ip : ∀ k,k<191100 → b.indices k=a.indices k) (mem : b.memory=a.memory) :
    MomentOperands b n u v labels positions := by
  have feature (i : ℕ) : mappedDotFeatureAt b i=mappedDotFeatureAt a i := by
    simp only [mappedDotFeatureAt,ip 185352 (by decide),ip 185353 (by decide),ip 185354 (by decide)]
  constructor
  · exact (ip _ (by decide)).trans d.count
  · intro i hi;simpa only [ip 185350 (by decide),ip 31 (by decide)] using d.labelSpan i hi
  · intro i hi;simpa only [ip 185355 (by decide),ip 31 (by decide)] using d.mapSpan i hi
  · intro i hi;simpa only [feature,ip 31 (by decide)] using d.featureSpan i hi
  · intro i hi;simpa only [ip 185356 (by decide),ip 31 (by decide)] using d.productSpan i hi
  · intro i hi;simpa only [mem,ip 185350 (by decide)] using d.labelWords i hi
  · intro i hi;simpa only [mem,ip 185355 (by decide)] using d.mapWords i hi
  · intro i hi;simpa only [mem,feature] using d.featureWords i hi
  · intro i hi;simpa only [mem,ip 185356 (by decide)] using d.productWords i hi

theorem arena_gather_and_store_moment (a : MachineState) (pc : a.pc=0) (n : ℕ)
    (u v : ℕ→ℂ) (labels positions : ℕ→ℕ) (inputs : MomentOperands a n u v labels positions) :
    ∃ t f,execute arenaGatherAndStoreMoment t a=some f ∧ Halted arenaGatherAndStoreMoment f ∧
      t≤(∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+76 ∧
      f.indices 31=a.indices 31+4*n+2 ∧ f.indices 0=a.indices 0 ∧
      NLAPolynomialDegree.readComplex f.memory (momentArenaAddress a) 0=
        (8:ℂ)*(∑ i∈Finset.range n,star (u i)*v i) ∧
      (∀ x,x<a.indices 31 → x≠momentArenaAddress a → x≠momentArenaAddress a+1 → f.memory x=a.memory x) ∧
      (∀ j,j<4 → f.indices (191100+j)=a.indices (191100+j)) ∧
      (∀ k,192200≤k → f.indices k=a.indices k ∧ f.registers k=a.registers k) := by
  let b := {run routeMomentArena a with pc:=0}
  obtain ⟨route,hr,address,zero,saved,bm⟩ := moment_arena_route a pc
  change momentStoreAddress b=momentArenaAddress a at address
  have bi (k : ℕ) (hk : k<191100) : b.indices k=a.indices k := by
    change (run routeMomentArena a).indices k=a.indices k
    apply run_index_outside
    intro ins member equal
    have all : routeMomentArena.all (fun q=>decide (191100≤destination q))=true := by decide +kernel
    have bound := of_decide_eq_true ((List.all_eq_true.mp all) ins member)
    omega
  have highRoute (k : ℕ) (hk : 192200≤k) : b.indices k=a.indices k := by
    change (run routeMomentArena a).indices k=a.indices k
    apply run_index_outside
    intro ins member equal
    have all : routeMomentArena.all (fun q=>decide (destination q<192200))=true := by decide +kernel
    have bound := of_decide_eq_true ((List.all_eq_true.mp all) ins member)
    omega
  have db : MomentOperands b n u v labels positions := inputs.transport bi bm
  obtain ⟨t,c,stage,hc,time,front,original,data,old,high,_,_⟩ := gather_and_store_moment b rfl n u v labels positions
    db.count db.labelSpan db.mapSpan db.featureSpan db.productSpan db.labelWords db.mapWords db.featureWords db.productWords
  let c0 := {c with pc:=0}
  obtain ⟨restore,hs,_⟩ := program_correct restoreMomentArena c0 rfl
  have cz : c.indices 192119=0 := (high _ (by decide)).1.trans zero
  have cs (j : ℕ) (hj : j<4) : c.indices (192110+j)=a.indices (191100+j) :=
    (high _ (by omega)).1.trans (saved j hj)
  obtain ⟨restored,cm⟩ := moment_arena_restore a c0 cz cs
  let f := relocateState (program routeMomentArena).length
    (relocateState gatherAndStoreMoment.length (run restoreMomentArena c0))
  have fi (k : ℕ) (out : k<191100 ∨ 191104≤k) : f.indices k=c.indices k := by
    change (run restoreMomentArena c0).indices k=c0.indices k
    apply run_index_outside
    intro ins member equal
    have all : restoreMomentArena.all (fun q=>decide (191100≤destination q ∧ destination q<191104))=true := by decide +kernel
    have bound := of_decide_eq_true ((List.all_eq_true.mp all) ins member)
    omega
  have fm : f.memory=c.memory := run_memory _ _
  refine ⟨9+1+(t+1+4),f,execute_sequence _ _ _ _ _ _ _ route hr
    (execute_sequence _ _ _ _ _ _ _ stage hc restore),
    halted_sequence _ _ _ (halted_sequence _ _ _ hs),by omega,?_,?_,?_,?_,restored,?_⟩
  · exact (fi _ (Or.inl (by decide))).trans (front.trans (by rw [bi 31 (by decide)]))
  · exact (fi _ (Or.inl (by decide))).trans (original.trans (bi _ (by decide)))
  · rw [fm];exact (address ▸ data)
  · intro x hx h0 h1
    exact (congrFun fm x).trans ((old x (by rwa [bi _ (by decide)])
      (address ▸ h0) (by simpa only [address] using h1)).trans (congrFun bm x))
  · intro k hk
    exact ⟨(fi k (Or.inr (by omega))).trans ((high k (by omega)).1.trans (highRoute k hk)),
      (congrFun (run_reals restoreMomentArena c0) k).trans
        ((high k (by omega)).2.trans (congrFun (run_reals routeMomentArena a) k))⟩
#print axioms MomentOperands.transport
#print axioms arena_gather_and_store_moment
end NLARootBatch.MomentConstruction
end
